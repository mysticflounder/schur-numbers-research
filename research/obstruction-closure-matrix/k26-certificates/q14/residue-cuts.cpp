// C++17. Necessary conditions on the 45 profiles in README.md.
// Actual site residue plus side: bits 0..3 low, 4..7 high.
#include <array>
#include <iostream>
#include <stdexcept>

namespace {
using Counts = std::array<int,8>;
constexpr int first[] = {99,8,7,6,5,3,2,2,6,6,6,99};
constexpr int last[]  = {0,8,8,8,8,12,11,10,8,7,6,0};
int residue(int x) { return 1 << ((x+8)%4); }

bool pass(const Counts& c) {
    std::array<int,256> ways{};
    for (int i = 0; i < 8; ++i) {
        int a = i%4;
        ways[1<<i] += c[i];
        ways[residue(2-a) << (i<4 ? 4 : 0)] += c[i];
        if (a%2 == 0) ways[residue(a/2) | residue(a/2+2)] += c[i];
        for (int j = i; j < 8; ++j) {
            int b = j%4;
            int sums = i == j ? c[i]*(c[i]+1)/2 : c[i]*c[j];
            int diffs = sums - (i == j ? c[i] : 0);
            int sum = residue(a+b);
            int diff = residue(b-a);
            if (j < 4) ways[sum | (sum<<4)] += sums;
            else if (i < 4) ways[sum<<4] += sums;
            if (i < 4 && j >= 4) ways[diff | (diff<<4)] += diffs;
            else ways[diff | residue(a-b)] += diffs;
        }
    }

    // ways[m] counts available occurrences whose entire list of
    // possible destinations is the bitmask m. Sum over subsets.
    for (int bit = 1; bit < 256; bit *= 2)
        for (int m = 0; m < 256; ++m)
            if (m & bit) ways[m] += ways[m^bit];
    for (int take = 1; take < 256; ++take) {
        int available = ways[255] - ways[255^take];
        if (available < 68*__builtin_popcount(static_cast<unsigned>(take))) return false;
    }
    return true;
}
} // namespace

int main() {
    int profiles = 0, empty = 0, total = 0, kept = 0;
    std::cout << "odd_low odd_high tested passed\n";
    for (int r = 0; r <= 11; ++r) for (int s = first[r]; s <= last[r]; ++s) {
        int tested = 0, passed = 0;
        for (int i = 0; i <= 11-r; ++i)
            for (int j = 0; j <= r; ++j)
                for (int k = 0; k <= 14-s; ++k)
                    for (int h = 0; h <= s; ++h) {
                        ++tested;
                        if (pass({i,j,11-r-i,r-j,k,h,14-s-k,s-h})) ++passed;
                    }
        if (tested != (12-r)*(r+1)*(15-s)*(s+1))
            throw std::logic_error("wrong table count");
        std::cout << r << ' ' << s << ' ' << tested << ' ' << passed << '\n';
        total += tested;
        kept += passed;
        ++profiles;
        if (!passed) ++empty;
    }
    std::cout << "profiles " << profiles << ", tables " << total
              << ", passed " << kept << ", empty " << empty << '\n';
    if (profiles != 45 || empty != 4 || total != 100972 || kept != 50767) return 1;
}
