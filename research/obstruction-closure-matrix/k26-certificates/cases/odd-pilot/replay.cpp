// Independent stride-two replay. Compile with C++17, run on one core.
// No input, random sampling, large frontiers or external libraries.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Count = std::uint64_t;
void verify(bool ok) {
    if (!ok) throw std::logic_error("invalid replay state");
}

// Interval scheduling in order of increasing deadline. The first available
// target >= release is safe: if some other interval gets it in an optimal
// matching, that interval can also take our later target. If this interval
// is unused, it can replace the occupant without reducing the matching size.
struct Jobs {
    struct Item { int release, next; };
    int head[546], count = 0, n;
    Item job[720];
    explicit Jobs(int endpoint) : n(endpoint) { std::fill_n(head, n, -1); }

    void add(int l, int r) {
        if (l >= n || r < 1) return;
        r = std::min(n-1, r);
        job[count] = {std::max(l, 1), head[r]};
        head[r] = count++;
    }
    bool covers(int parity) const {
        int need = n / 2 - 1;
        if (count < need) return false;
        int may_miss = count - need;
        Count free[9];
        std::fill_n(free, 9, parity ? 0xaaaaaaaaaaaaaaaaULL : 0x5555555555555555ULL);
        free[0] &= ~Count{1};
        free[(n/2)/64] &= ~(Count{1} << ((n/2)%64));
        for (int r = 1; r < n; ++r) {
            for (int j = head[r]; j != -1; j = job[j].next) {
                int l = job[j].release;
                int w = l/64;
                Count bits = free[w] & (~Count{0} << (l%64));
                while (!bits && w < r/64) bits = free[++w];
                if (!bits || w*64 + __builtin_ctzll(bits) > r) {
                    if (--may_miss < 0) return false;
                } else {
                    free[w] ^= bits & -bits;
                    if (--need == 0) return true;
                }
            }
        }
        return !need;
    }
};

struct Span { int lo, hi; };
struct Ranks {
    Span by[2][25];
    int size[2] = {};
    int fixed[25], nf = 0;
    bool pinned[547] = {};
    void add(int l, int r) {
        by[l%2][size[l%2]++] = {l, r};
        if (l == r) {
            verify(!pinned[l]);
            fixed[nf++] = l;
            pinned[l] = true;
        }
    }
    bool conflict(int n) const {
        for (int i=0; i<nf; ++i)
            for (int j=i; j<nf; ++j) {
                int z = fixed[i] + fixed[j];
                if (z == n || (z < n && pinned[z])) return true;
            }
        return false;
    }
    bool feasible(int n, int parity) const {
        Jobs ev(n);
        for (int i=0; i<size[parity]; ++i) {
            const Span a = by[parity][i];
            ev.add(a.lo, a.hi);
            ev.add(n-a.hi, n-a.lo);
        }
        for (int i=0; i<size[0]; ++i)
            ev.add(by[0][i].lo/2, by[0][i].hi/2);
        // Mixed ranks give odd sums and gaps. Like parities give even
        // sums and gaps, with the diagonal supplying only a doubled sum.
        for (int p=0; p<=1-parity; ++p) {
            int q = p ^ parity;
            for (int i=0; i<size[p]; ++i) {
                Span a = by[p][i];
                if (!parity) ev.add(2*a.lo, 2*a.hi);
                for (int j=0; j<(parity ? size[q] : i); ++j) {
                    Span b = by[q][j];
                    ev.add(a.lo+b.lo, a.hi+b.hi);
                    ev.add(std::max(a.lo,b.lo)-std::min(a.hi,b.hi),
                           std::max(a.hi-b.lo,b.hi-a.lo));
                }
            }
        }
        return ev.covers(parity);
    }
};

// Each bin has 'width' possible sites at spacing two starting at 'start'.
struct Bin { int start, width, used; };
struct Histogram { Bin bins[25]; int length=0; };
struct Row { Count odd=0, even=0, triple=0, active=0, complete=0, children=0; };
using Set = std::vector<int>;
using Answers = std::set<Set>;

bool sumfree(const Set& a) {
    bool in[547] = {};
    for (int x : a) in[x] = true;
    for (int x : a) for (int y : a) if (x+y <= 546 && in[x+y]) return false;
    return true;
}
bool maximal(Set a, int n) {
    if (!sumfree(a)) return false;
    for (int x=1; x<n; ++x) if (std::find(a.begin(), a.end(), x)==a.end()) {
        a.push_back(x);
        if (sumfree(a)) return false;
        a.pop_back();
    }
    return true;
}

Count choose[137][11] = {};
struct Replay {
    int n;
    std::array<Row,201> rows{};
    Answers found;
    explicit Replay(int endpoint) : n(endpoint) {}

    void visit(const Histogram& h, int depth) {
        Row& row = rows.at(depth);
        int best = -1, score = 0;
        Ranks r;
        for (int i=0; i<h.length; ++i) {
            auto [a,w,k] = h.bins[i];
            const int slack = w-k;
            if (k*slack > score) { score=k*slack; best=i; }
            for (int j=0; j<k; ++j) r.add(a+2*j, a+2*(j+slack));
        }
        if (r.conflict(n)) { ++row.triple; return; }
        if (!r.feasible(n,1)) { ++row.odd; return; }
        if (!r.feasible(n,0)) { ++row.even; return; }
        if (best < 0) {
            Set a(r.fixed, r.fixed+r.nf);
            a.push_back(n);
            std::sort(a.begin(), a.end());
            verify(maximal(a,n) && found.insert(a).second);
            ++row.complete;
            return;
        }
        ++row.active;
        auto [a,w,k] = h.bins[best];
        const int l=w/2, u=w-l;
        Histogram child;
        for (int i=0; i<h.length; ++i)
            if (i != best) child.bins[child.length++] = h.bins[i];
        const int keep = child.length;
        Count account = 0;
        // Reverse allocation order. Check coverage by the number of
        // distinct subsets represented in the selected bin.
        for (int right=0; right<=k; ++right) {
            int left = k-right;
            if (right > u || left > l) continue;
            child.length = keep;
            if (left) child.bins[child.length++] = {a,l,left};
            if (right) child.bins[child.length++] = {a+2*l,u,right};
            account += choose[l][left]*choose[u][right];
            ++row.children;
            visit(child,depth+1);
        }
        verify(account == choose[w][k]);
    }
    void run(int oddLow, int evenLow, int oddHigh, int evenHigh) {
        Histogram h;
        int m=(n-2)/4;
        for (Bin b : {Bin{1,m,oddLow}, Bin{2,m,evenLow}, Bin{n/2+2,m,oddHigh},
                      Bin{n/2+1,m,evenHigh}}) {
            verify(b.used >= 0 && b.used <= m && b.used <= 10);
            if (b.used) h.bins[h.length++] = b;
        }
        verify(oddLow+evenLow+oddHigh+evenHigh <= 25);
        visit(h,0);
    }
};

void controls(int n) {
    // Direct ternary enumeration of complementary pairs excludes only
    // the midpoint and the pairs that would sum to the fixed endpoint.
    Answers want;
    Set word{n};
    auto walk = [&](auto&& self, int i) -> void {
        if (i == n/2) {
            if (maximal(word,n)) {
                Set copy=word;
                std::sort(copy.begin(),copy.end());
                want.insert(copy);
            }
            return;
        }
        self(self,i+1);
        for (int x : {i,n-i}) {
            word.push_back(x);
            self(self,i+1);
            word.pop_back();
        }
    };
    walk(walk,1);
    Replay replay(n);
    int width=(n-2)/4;
    for (int i=0; i<=width; ++i) for (int j=0; j<=width; ++j)
        for (int k=0; k<=width; ++k) for (int l=0; l<=width; ++l)
            if (i+j+k+l <= n/2-1) replay.run(i,j,k,l);
    verify(!want.empty() && replay.found == want);
    std::cerr << "control " << n << " maximal " << want.size() << " exact\n";
}
} // namespace

int main() {
    for (int i=0; i<=136; ++i) {
        choose[i][0]=1;
        for (int j=1; j<=std::min(i,10); ++j)
            choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    for (int n : {10,14,18,22,26}) controls(n);
    Replay replay(546);
    replay.run(7,4,10,4);
    Count pending=1, total=0;
    std::cout << "depth tested odd even triple active complete children\n";
    for (int d=0; pending; ++d) {
        const Row& r = replay.rows.at(d);
        verify(r.odd+r.even+r.triple+r.active+r.complete == pending);
        total += pending;
        std::cout << d << ' ' << pending << ' ' << r.odd << ' ' << r.even << ' '
                  << r.triple << ' ' << r.active << ' ' << r.complete << ' ' << r.children << '\n';
        pending=r.children;
    }
    std::cerr << "nodes " << total << " survivors " << replay.found.size()
              << " cpu " << double(std::clock())/CLOCKS_PER_SEC << '\n';
    for (const Set& a : replay.found) {
        std::cerr << "survivor";
        for (int x : a) std::cerr << ' ' << x;
        std::cerr << '\n';
    }
}
