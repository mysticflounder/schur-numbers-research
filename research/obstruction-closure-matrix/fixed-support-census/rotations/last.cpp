// Independent last-distance replay. The first n-1 distances (apart from
// a mandatory 182) are visited in increasing order with no rotation-based
// branching. Only the final free distance is filtered by the rotations.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>

namespace {
constexpr int D = 271;
using Sites = std::bitset<D+1>;
using Rules = std::bitset<3429>;
std::array<Sites,3429> forbidden;
std::array<Sites,D+1> larger;
std::array<Rules,D+1> supported;
std::array<int,6> values;
long long prefixes, leaves, passed;

void check(bool b) {
    if (!b) throw std::logic_error("bad direct replay");
}
void prepare() {
    for (int last = 0; last <= D; ++last)
        for (int z = last+1; z <= D; ++z) larger[last].set(z);
    int index = 0;
    for (int m = 150; m >= 2; --m) {
        int width = (3*m+10)/11;
        for (int j = m/2; j >= 1; --j) if (std::gcd(j,m) == 1) {
            check(index < 3429);
            int residue = 0;
            for (int d = 1; d <= D; ++d) {
                residue += j;
                if (residue >= m) residue -= m;
                if (residue < width || residue > m-width) forbidden[index].set(d);
                else supported[d].set(index);
            }
            ++index;
        }
    }
    check(index == 3429);
}
// Each new site is compared with a sum-free partial set by checking all
// Schur equations involving that site. The new site may be smaller than 182.
bool ok(int used, int x) {
    for (int i = 0; i < used; ++i) {
        int a = values[i];
        if (x == a || 2*x == a) return false;
        for (int j = 0; j < used; ++j)
            if (a+x == values[j] || a+values[j] == x) return false;
    }
    return true;
}
void go(int used, int next, int goal, const Rules& can) {
    if (used+1 < goal) {
        for (int d = next; d <= D-(goal-used-1); ++d) if (ok(used,d)) {
            values[used] = d;
            go(used+1,d+1,goal,can & supported[d]);
        }
        return;
    }
    ++prefixes;
    Sites cand = larger[next-1];
    for (auto i = can._Find_first(); i < can.size(); i = can._Find_next(i)) {
        cand &= forbidden[i];
        if (cand.none()) return;
    }
    for (auto y = cand._Find_first(); y <= D; y = cand._Find_next(y)) {
        ++leaves;
        if (!ok(used,static_cast<int>(y))) continue;
        ++passed;
        values[used] = static_cast<int>(y);
        auto row = values;
        // Unused entries hold zeros. Sort all six and omit them.
        for (int i = goal; i < 6; ++i) row[i] = 0;
        std::sort(row.begin(),row.end());
        for (int i = 6-goal; i < 6; ++i)
            std::cout << row[i] << (i == 5 ? '\n' : ' ');
    }
}
} // namespace

int main() {
    prepare();
    for (int n : {4,5,6}) {
        prefixes = leaves = passed = 0;
        if (n == 6) {
            values[0] = 182;
            go(1,1,n,supported[182]);
        } else {
            Rules all;
            all.set();
            go(0,1,n,all);
        }
        std::cerr << "size=" << n << " prefixes=" << prefixes
                  << " candidates=" << leaves << " exceptions=" << passed << '\n';
    }
    std::cout.flush();
    check(std::cout.good());
}
