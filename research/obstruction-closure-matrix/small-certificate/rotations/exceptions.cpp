// C++20, with libstdc++ for bitset::_Find_first / _Find_next.
// Enumerate the sum-free distance sets that defeat every rotation in the list.
// The printed sets are the entire interface to the second calculation.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int bound = 272;                 // distances 1..271
using Mask = std::bitset<bound>;
using Prefix = std::array<int, 6>;
std::vector<Mask> rules;
Mask unary[bound], binary[bound][bound];
Mask domain;
long long nodes, emitted;

void require(bool b) {
    if (!b) throw std::logic_error("invalid enumeration");
}

void prepare() {
    for (int d = 1; d < bound; ++d) {
        domain.set(d);
        if (2*d < bound) unary[d].set(2*d);
        if (d%2 == 0) unary[d].set(d/2);
        for (int e = 1; e < bound; ++e) {
            binary[d][e].set(std::abs(d-e));
            if (d+e < bound) binary[d][e].set(d+e);
        }
    }
    for (int m = 2; m <= 150; ++m) {
        for (int j = 1; 2*j <= m; ++j) if (std::gcd(j,m) == 1) {
            Mask bad;
            for (int d = 1; d < bound; ++d) {
                int r = (j*d)%m;
                if (11*std::min(r,m-r) < 3*m) bad.set(d);
            }
            rules.push_back(bad);
        }
    }
    std::stable_sort(rules.begin(), rules.end(),
                     [](const Mask& a, const Mask& b) { return a.count() < b.count(); });
}

void emit(Prefix p, int n) {
    require(4 <= n && n <= 6);
    // Use a container with exactly n entries for sorted output.
    std::vector<int> x(p.begin(), p.begin()+n);
    std::sort(x.begin(), x.end());
    for (int i = 0; i < n; ++i) {
        require(x[i] > 0 && x[i] < bound && (i == 0 || x[i-1] < x[i]));
        for (int j = 0; j <= i; ++j)
            require(!std::binary_search(x.begin(), x.end(), x[i]+x[j]));
        std::cout << (i ? " " : "") << x[i];
    }
    std::cout << '\n';
    ++emitted;
}

bool live(int i, const Prefix& p, int k) {
    for (int t = 0; t < k; ++t) if (rules[i][p[t]]) return false;
    return true;
}

// p[0..k) is sum-free. avail includes all options that still respect the
// branch choices and preserve sum-freeness individually. Every rule before
// begin is already defeated by p. No entry after the prefix is consulted.
void visit(Prefix& p, int k, int n, Mask avail, int begin) {
    require(0 <= k && k <= n && n <= 6);
    ++nodes;
    int end = static_cast<int>(rules.size());
    int i = begin;
    while (i < end && !live(i,p,k)) ++i;
    if (k == n) {
        if (i == end) emit(p,n);
        return;
    }
    if (k+1 == n) {
        // The last distance must defeat every remaining live rotation.
        for (int u = i; u < end && avail.any(); ++u)
            if (live(u,p,k)) avail &= rules[u];
        for (auto d = avail._Find_first(); d < bound; d = avail._Find_next(d)) {
            p[k] = static_cast<int>(d);
            emit(p,n);
        }
        return;
    }
    // If every rotation is defeated, partition all legal completions by
    // their least remaining element. Otherwise pick any live rotation and
    // partition by the least remaining distance defeating that rotation.
    Mask choices = avail;
    if (i < end) {
        choices &= rules[i];
        int examined = 0;
        for (int u = i+1; u < end && examined < 10; ++u) if (live(u,p,k)) {
            Mask alternative = avail & rules[u];
            if (alternative.count() < choices.count()) choices = alternative;
            ++examined;
        }
    }
    for (auto d = choices._Find_first(); d < bound; d = choices._Find_next(d)) {
        // Retain smaller elements outside choices.
        avail.reset(d);
        Mask next = avail & ~unary[d];
        for (int t = 0; t < k; ++t) next &= ~binary[d][p[t]];
        p[k] = static_cast<int>(d);
        visit(p,k+1,n,next,i);
    }
}
} // namespace

int main() {
    prepare();
    std::cerr << "rotations=" << rules.size() << " density=3/11\n";
    for (int n : {4,5,6}) {
        Prefix p{};
        nodes = emitted = 0;
        if (n == 6) {
            p[0] = 182;
            Mask rest = domain & ~unary[182];
            rest.reset(182);
            visit(p,1,n,rest,0);
        } else {
            visit(p,0,n,domain,0);
        }
        std::cerr << "size=" << n << " pinned=" << (n == 6 ? 182 : 0)
                  << " nodes=" << nodes << " exceptions=" << emitted << '\n';
        if (n == 4) require(emitted == 0);
    }
    std::cout.flush();
    require(std::cout.good());
}
