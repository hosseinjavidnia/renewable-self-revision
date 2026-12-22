// Independent finite-horizon benchmark. Propagate the original fair law, dropping
// histories at their first failed operation. No proposed limiting law or formula
// relating overflow to revision counts enters the recurrence.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Cell = std::array<double, 6>; // probability, and five probability-weighted sums

// At physical stocks (i,j) store the totals of surviving histories only.
// A target state may receive several deposits, including rejected deposits
// that leave its stocks unchanged. Count each possible transaction separately.
struct Edge {
    int from;
    int to;
    Cell increment;
};

void run(int B, const std::vector<int> &times) {
    const int stride = B + 1;
    auto id = [stride](int i, int j) { return i * stride + j; };
    std::vector<Cell> cur(stride * stride), nxt(stride * stride);
    std::vector<Edge> edges;
    for (int i = 0; i <= B; ++i) {
        for (int j = B - i; j <= B; ++j) {
            for (int store : {1, 2}) {
                for (int change : {-1, 1}) {
                    int x = i + (store == 1 ? change : 0);
                    int y = j + (store == 2 ? change : 0);
                    if (x < 0 || y < 0)
                        continue;
                    double u1 = std::max(x - B, 0), u2 = std::max(y - B, 0);
                    x = std::min(x, B);
                    y = std::min(y, B);
                    if (x + y < B)
                        continue;
                    double ja = (change < 0);
                    double jb = (store == 1 ? change < 0 : change > 0);
                    // Integrate an independent flip of the A indicator per step.
                    double jc = .75 * ja + .25 * (1. - ja);
                    edges.push_back(
                        {id(i, j), id(x, y), Cell{0., u1, u2, .5 - ja, .5 - jb, .5 - jc}});
                }
            }
        }
    }

    cur[id(B, B)][0] = 1.;
    double logp = 0.;
    size_t index = 0;
    for (int step = 1; step <= times.back(); ++step) {
        std::fill(nxt.begin(), nxt.end(), Cell{});
        for (const auto &e : edges) {
            const Cell &src = cur[e.from];
            Cell &dst = nxt[e.to];
            for (int k = 0; k < 6; ++k)
                dst[k] += .25 * (src[k] + src[0] * e.increment[k]);
        }
        cur.swap(nxt);
        if (step % 256 == 0 || step == times[index]) {
            // Periodically renormalize every moment by the same positive factor.
            std::array<long double, 6> sums{};
            for (const auto &c : cur)
                for (int k = 0; k < 6; k++)
                    sums[k] += c[k];
            if (!(sums[0] > 0 && sums[0] <= 1. + 1.e-12))
                throw std::runtime_error("invalid survival mass");
            logp += std::log(sums[0]);
            if (step == times[index]) {
                std::cout << B << "," << step << "," << logp;
                for (int k = 1; k < 6; ++k)
                    std::cout << "," << B * sums[k] / (sums[0] * step);
                std::cout << std::endl;
                index++;
            }
            const double scale = 1. / sums[0];
            for (auto &c : cur)
                for (double &v : c)
                    v *= scale;
        }
    }
}

int main(int argc, char **argv) {
    std::cout << std::setprecision(17) << "B,n,log_survival,bu1,bu2,da,db,dc\n";
    if (argc == 2 && std::string(argv[1]) == "small") {
        for (int B : {1, 2, 3, 4})
            run(B, {1, 2, 3, 4, 5, 6, 7});
    } else {
        for (int B : {4, 8, 16, 32, 64}) {
            int m = B * B;
            run(B, {2 * m, 8 * m, 32 * m, 128 * m});
        }
    }
}
