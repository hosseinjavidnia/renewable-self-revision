// Independent numerical benchmark under the original six equally likely
// transactions. Dropping non-ready histories is the only selection.
// Propagate survival probability and weighted cumulative rewards together.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Cell = std::array<double, 5>; // probability, U1, U2, D shortfall, E shortfall
struct Edge {
    int from;
    int to;
    Cell increment;
};
struct Offer {
    int dx, dy;
    bool d, e;
};
constexpr Offer offers[] = {{-1, 0, true, true},  {0, -1, false, true}, {-1, -1, true, false},
                            {1, 0, false, false}, {0, 1, true, false},  {1, 1, false, true}};

void run(int B, const std::vector<int> &times) {
    const int stride = B + 1;
    auto id = [stride](int x, int y) { return x * stride + y; };
    std::vector<Cell> cur(stride * stride), nxt(stride * stride);
    std::vector<Edge> edges;
    for (int i = 0; i <= B; ++i) {
        for (int j = B - i; j <= B; ++j) {
            for (const Offer &o : offers) {
                int x = i + o.dx, y = j + o.dy;
                if (x < 0 || y < 0)
                    continue;
                double u1 = std::max(x - B, 0), u2 = std::max(y - B, 0);
                x = std::min(x, B);
                y = std::min(y, B);
                if (x + y < B)
                    continue;
                edges.push_back({id(i, j), id(x, y), Cell{0., u1, u2, .5 - o.d, .5 - o.e}});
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
            for (int k = 0; k < 5; ++k)
                dst[k] += (1. / 6.) * (src[k] + src[0] * e.increment[k]);
        }
        cur.swap(nxt);
        if (step % 128 == 0 || step == times[index]) {
            // Periodic renormalization preserves the ratios of rewards to mass.
            std::array<long double, 5> sums{};
            for (const auto &c : cur)
                for (int k = 0; k < 5; k++)
                    sums[k] += c[k];
            if (!(sums[0] > 0 && sums[0] <= 1. + 1.e-12))
                throw std::runtime_error("invalid survival mass");
            logp += std::log(sums[0]);
            if (step == times[index]) {
                std::cout << B << "," << step << "," << logp;
                for (int k = 1; k < 5; ++k)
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
    std::cout << std::setprecision(17) << "B,n,log_survival,bu1,bu2,dd,de\n";
    if (argc == 2 && std::string(argv[1]) == "small") {
        for (int B : {1, 2, 3, 4})
            run(B, {1, 2, 3, 4, 5, 6});
    } else {
        for (int B : {8, 16, 32, 64})
            run(B, {64 * B * B});
    }
}
