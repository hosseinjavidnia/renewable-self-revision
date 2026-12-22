// Standalone conditional and direct samplers. Build with -O3 -std=c++17.
// No fitted slopes, eigenvalues, cost coefficients or power laws enter the samplers.
#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
void require(bool ok) {
    if (!ok)
        throw runtime_error("path or input check failed");
}
struct Edge {
    int to, u, v;
};
struct Walk {
    int pos = 0, ua = 0, ub = 0, a = 0, b = 0, c = 0;
    inline void update(const Edge &e, int k, bool flip) {
        pos = e.to;
        ua += e.u;
        ub += e.v;
        a += (k < 2);
        b += (k == 0 || k == 3);
        c += ((k < 2) ^ flip);
    }
};
static int index_of(int i, int j) {
    int t = i + j;
    return t * (t + 1) / 2 + j;
}
struct Model {
    int B, dead;
    vector<array<Edge, 4>> edges;
    vector<array<int, 2>> stocks;
    explicit Model(int cap) : B(cap), dead((B + 1) * (B + 2) / 2), edges(dead), stocks(dead) {
        for (int i = 0; i <= B; i++)
            for (int j = 0; j <= B - i; j++) {
                int s = index_of(i, j);
                stocks[s] = {B - i, B - j};
                for (int k = 0; k < 4; k++) {
                    // Offers 0,1 take one at the indicated store. 2,3 add one.
                    int x = B - i - (k == 0) + (k == 2), y = B - j - (k == 1) + (k == 3);
                    int o1 = max(0, x - B), o2 = max(0, y - B);
                    x -= o1;
                    y -= o2;
                    int dest = (x < 0 || y < 0 || x + y < B) ? dead : index_of(B - x, B - y);
                    edges[s][k] = {dest, o1, o2};
                }
            }
    }
    void next(const double *v, double *out) const {
        for (int i = 0; i < dead; i++) {
            const auto &e = edges[i];
            out[i] = ((v[e[0].to] + v[e[1].to]) + (v[e[2].to] + v[e[3].to])) * .25;
        }
        out[dead] = 0.0;
    }
    void record(ostream &out, const Walk &w, int n, int id) const {
        require(w.pos < dead);
        auto [x, y] = stocks[w.pos];
        require(2 * w.a - n == 2 * B - x - y - w.ua - w.ub);
        require(2 * w.b - n == y - x - w.ua + w.ub);
        require(x >= 0 && y >= 0 && x + y >= B && x <= B && y <= B);
        out << id << ',' << x << ',' << y << ',' << w.ua << ',' << w.ub << ',' << w.a << ','
            << w.b << ',' << w.c << '\n';
    }
};
ofstream output(int B, int n, const string &mode) {
    ofstream out("results/" + mode + "_" + to_string(B) + "_" + to_string(n) + ".csv");
    require(out.good());
    out << "id,stock1,stock2,U1,U2,A,B,C\n";
    return out;
}
mt19937_64 stream(int master, int B, int n) {
    seed_seq init{master, B, n};
    return mt19937_64(init);
}
void direct(const Model &m, ostream &totals) {
    const int n = 2 * m.B * m.B, draws = 250000;
    auto rng = stream(65031202, m.B, n);
    auto out = output(m.B, n, "fair");
    int count = 0;
    for (int id = 0; id < draws; id++) {
        Walk w;
        for (int t = 0; t < n; t++) {
            auto r = rng();
            int k = r >> 62;
            const auto &e = m.edges[w.pos][k];
            w.update(e, k, (r & 3) == 0);
            if (w.pos == m.dead)
                break;
        }
        if (w.pos != m.dead) {
            m.record(out, w, n, id);
            count++;
        }
    }
    out.close();
    require(out.good());
    totals << "fair," << m.B << ',' << n << ',' << draws << ',' << count << ",\n";
}
void sample_conditioned(const Model &m, int n, int draws, ostream &totals) {
    const int stride = m.dead + 1, block = 256;
    // h_k(x) gives survival through k more offers. h_0=1 on live states.
    // Store checkpoints, then recompute short blocks in reverse order.
    int nb = (n + block - 1) / block;
    vector<double> checkpoints(nb * stride), v(stride, 1.), w(stride);
    v[m.dead] = 0.;
    for (int k = 0; k < n; k++) {
        if (k % block == 0)
            copy(v.begin(), v.end(), checkpoints.begin() + k / block * stride);
        m.next(v.data(), w.data());
        v.swap(w);
    }
    require(v[0] > 1e-250 && v[0] <= 1);
    totals << "conditional," << m.B << ',' << n << ',' << draws << ',' << draws << ','
           << setprecision(17) << log(v[0]) << '\n';
    auto rng = stream(65031203, m.B, n);
    vector<Walk> paths(draws);
    vector<double> local(block * stride);
    for (int l = nb - 1; l >= 0; l--) {
        int length = min(block, n - block * l);
        copy_n(checkpoints.data() + l * stride, stride, local.data());
        for (int j = 1; j < length; j++)
            m.next(local.data() + (j - 1) * stride, local.data() + j * stride);
        for (int j = length - 1; j >= 0; j--) {
            const double *h = local.data() + j * stride;
            for (Walk &p : paths) {
                const auto &e = m.edges[p.pos];
                // Sample distinct offers even if they have the same destination.
                double s0 = h[e[0].to], s1 = s0 + h[e[1].to], s2 = s1 + h[e[2].to],
                       s3 = s2 + h[e[3].to];
                auto r = rng();
                const double u = double(r >> 11) * 0x1.0p-53 * s3;
                int k = (u >= s0) + (u >= s1) + (u >= s2);
                // The independent flip uses two disjoint low bits.
                if (e[k].to == m.dead || !(s3 > 0))
                    throw runtime_error("impossible offer");
                p.update(e[k], k, (r & 3) == 0);
            }
        }
    }
    auto out = output(m.B, n, "conditional");
    for (int i = 0; i < draws; i++)
        m.record(out, paths[i], n, i);
    out.close();
    require(out.good());
}
int main(int argc, char **argv) {
    require(argc == 2);
    int B = stoi(argv[1]);
    require(B == 4 || B == 8 || B == 16 || B == 32 || B == 64);
    Model m(B);
    ofstream totals("results/sizes_" + to_string(B) + ".csv");
    totals << "sampler,B,n,assigned,survivors,log_survival\n";
    direct(m, totals);
    for (int t : {2, 8, 32, 128}) {
        int n = t * B * B;
        sample_conditioned(m, n, min(16384, 131072 / B), totals);
        totals.flush();
        require(totals.good());
    }
    return 0;
}
