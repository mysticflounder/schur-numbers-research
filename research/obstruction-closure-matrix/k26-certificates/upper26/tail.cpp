// C++17. Integer dynamic program for the two rows of README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using I = std::int64_t;
constexpr int N = 546, H = 273, K = 272, M = 25, D = 303;
constexpr I inf = I{1} << 50;
using List = std::array<int, M + 1>;  // Entries start at 1.

struct Profile {
    List low{}, reflected{};
};

struct Cut {
    I constant = 0;
    List low{}, reflected{};

    // Each gap is less than D. The same gap formula applies on both sides.
    void gaps(List& coefficients, int count) {
        for (int i = 1; i <= count; ++i)
            for (int j = i + 1; j <= count; ++j) {
                constant += D;
                ++coefficients[i];
                --coefficients[j];
            }
    }

    // The profile chooses which affine minorants to add to the running sum.
    // It need not be a feasible set of sites.
    void add(const Profile& profile, int p, int q) {
        gaps(low, p);
        gaps(reflected, q);
        for (int i = 1; i <= p; ++i) {
            int l = profile.low[i];
            for (int j = i; j <= p; ++j) {
                if (l + profile.low[j] >= D) continue;
                constant += D;
                --low[i];
                --low[j];  // Also applied when i == j.
            }
            for (int j = 1; j <= q; ++j) {
                int b = profile.reflected[j];
                for (int sign : {-1, 1}) {
                    if (b + sign * l <= N - D) continue;
                    constant += D - N;
                    reflected[j] += 1;
                    low[i] += sign;
                }
            }
        }
    }
};

int loss(int z) { return std::max(0, D - z); }

int single(int a, int y) {
    return loss(a) + loss(N - a) + (a % 2 ? D - y : loss(a / 2));
}

// Minimize the sum of h cuts and h copies of the exact single-site and
// inversion terms. Keep the first minimizer in the order skip, low, high.
I minimum(int p, int q, int y, int h, const Cut& cut, Profile& profile) {
    using Grid = std::array<std::array<I, 17>, 11>;
    using Choices = std::array<std::array<unsigned char, 17>, 11>;
    Grid previous{}, next{};
    for (auto& row : previous) row.fill(inf);
    previous[0][0] = 0;
    std::array<Choices, K + 1> choice{};
    for (int x = 1; x <= K; ++x) {
        const int u = single(x, y), v = single(N - x, y);
        for (int i = 0; i <= p; ++i)
            for (int j = 0; j <= q; ++j) {
                I best = previous[i][j];
                auto& action = choice[x][i][j];
                if (i && previous[i-1][j] != inf) {
                    I a = previous[i-1][j] + I{x} * cut.low[i] + I{h} * (u + j*D);
                    if (a < best) { best = a; action = 1; }
                }
                if (j && previous[i][j-1] != inf) {
                    I b = previous[i][j-1] + I{x} * cut.reflected[j] + I{h} * v;
                    if (b < best) { best = b; action = 2; }
                }
                next[i][j] = best;
            }
        previous = next;
    }
    int i = p, j = q;
    for (int x = K; x >= 1; --x) {
        auto action = choice[x][i][j];
        if (action == 1) profile.low[i--] = x;
        if (action == 2) profile.reflected[j--] = x;
    }
    if (i || j || previous[p][q] == inf) throw std::logic_error("incomplete path");
    return previous[p][q] + cut.constant;
}

void check(int q, int o, int y, int rounds, I expected) {
    if ((q != 15 && q != 16) || rounds < 1 || rounds > 255)
        throw std::logic_error("row outside bounds");
    const int p = M - q;
    I limit = I{D} * (M*M + 3*M - q*(q+1)/2 - 2*K) - o*y;
    for (int z = 1; z < N; ++z) if (z != H) limit += loss(z);
    Profile current, sum;
    for (int i = 1; i <= p; ++i) current.low[i] = 11*i;
    for (int j = 1; j <= q; ++j) current.reflected[j] = 98 + 11*j;
    Cut cut;
    I value = 0;
    for (int h = 1; h <= rounds; ++h) {
        Profile average;
        for (int i = 1; i <= M; ++i) {
            sum.low[i] += current.low[i];
            sum.reflected[i] += current.reflected[i];
            average.low[i] = (2*sum.low[i] + h)/(2*h);
            average.reflected[i] = (2*sum.reflected[i] + h)/(2*h);
        }
        cut.add(average, p, q);
        value = minimum(p, q, y, h, cut, current);
    }
    const I bound = rounds * limit;
    std::cout << "q=" << q << " o_min=" << o << " Y=" << y << " h=" << rounds
              << " minimum=" << value << " limit=" << bound
              << " difference=" << value - bound << '\n';
    if (value != expected || value <= bound) throw std::logic_error("row failed");
}
} // namespace

int main() {
    check(16, 0, 0, 2, 107723);
    check(15, 8, 80, 255, 14277931);
}
