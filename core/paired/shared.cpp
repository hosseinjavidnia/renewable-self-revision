// Readiness conditioned paths under six equiprobable correlated offers.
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
struct Cell {
    int to[6];
    int u[6], v[6];
    int x, y;
};
struct Path {
    int state = 0, u = 0, v = 0, d = 0, e = 0;
};
void test(bool b) {
    if (!b)
        throw runtime_error("invalid conditional sample");
}
int main(int argc, char **argv) {
    test(argc == 2);
    int B = stoi(argv[1]);
    test(B == 8 || B == 16 || B == 32 || B == 64);
    int n = 64 * B * B, count = 4096, step = 256;
    int dead = (B + 1) * (B + 2) / 2, L = dead + 1;
    auto index = [](int i, int j) {
        int s = i + j;
        return s * (s + 1) / 2 + i;
    };
    // Withdraw at store one, two or both, then the three matching deposits.
    vector<Cell> a(dead);
    for (int i = 0; i <= B; i++)
        for (int j = 0; j <= B - i; j++) {
            Cell &q = a[index(i, j)];
            q.x = B - i;
            q.y = B - j;
            for (int k = 0; k < 6; k++) {
                int y1 = (k % 3 == 1 ? 0
                          : k < 3    ? 1
                                     : -1),
                    y2 = (k % 3 == 0 ? 0
                          : k < 3    ? 1
                                     : -1);
                int w = i + y1, z = j + y2;
                q.u[k] = max(0, -w);
                q.v[k] = max(0, -z);
                w = max(0, w);
                z = max(0, z);
                q.to[k] = w + z > B ? dead : index(w, z);
            }
        }
    // Backward probabilities depend only on the current stocks and the time left.
    auto advance = [&](const double *h, double *r) {
        for (int t = 0; t < dead; t++) {
            auto &o = a[t].to;
            r[t] = (h[o[0]] + h[o[1]] + h[o[2]] + h[o[3]] + h[o[4]] + h[o[5]]) / 6.;
        }
        r[dead] = 0;
    };
    // Scale each block by the survival probability from full stock.
    test(n % step == 0);
    vector<double> chk(n / step * L), h(L, 1.), r(L), tmp(step * L);
    h[dead] = 0;
    double logprob = 0;
    for (int k = 0; k < n; k++) {
        if (k % step == 0)
            copy_n(h.data(), L, chk.data() + k / step * L);
        advance(h.data(), r.data());
        h.swap(r);
        if (k % step == step - 1) {
            double s = h[0];
            test(s > 0.);
            logprob += log(s);
            for (double &x : h)
                x /= s;
        }
    }
    seed_seq init{65031204, B, n};
    mt19937_64 rnd(init);
    vector<Path> paths(count);
    for (int block = n / step - 1; block >= 0; block--) {
        copy_n(chk.data() + block * L, L, tmp.data());
        for (int j = 1; j < step; j++)
            advance(tmp.data() + (j - 1) * L, tmp.data() + j * L);
        for (int j = step - 1; j >= 0; j--) {
            const double *v = tmp.data() + j * L;
            for (auto &p : paths) {
                auto &q = a[p.state];
                auto &o = q.to;
                double s0 = v[o[0]], s1 = s0 + v[o[1]], s2 = s1 + v[o[2]], s3 = s2 + v[o[3]],
                       s4 = s3 + v[o[4]], s5 = s4 + v[o[5]];
                double u = double(rnd() >> 11) * 0x1.0p-53 * s5;
                int e = (u >= s0) + (u >= s1) + (u >= s2) + (u >= s3) + (u >= s4);
                test(v[o[e]] > 0.);
                p.state = o[e];
                p.u += q.u[e];
                p.v += q.v[e];
                p.d += (e == 0 || e == 2 || e == 4);
                p.e += (e == 0 || e == 1 || e == 5);
            }
        }
    }
    ofstream out("paired_" + to_string(B) + ".csv");
    out << "id,x,y,U1,U2,D,E\n";
    for (int i = 0; i < count; i++) {
        auto &p = paths[i];
        auto &q = a[p.state];
        out << i << ',' << q.x << ',' << q.y << ',' << p.u << ',' << p.v << ',' << p.d << ','
            << p.e << '\n';
    }
    out.close();
    test(out.good());
    cout << B << ',' << n << ',' << setprecision(17) << logprob << '\n';
}
