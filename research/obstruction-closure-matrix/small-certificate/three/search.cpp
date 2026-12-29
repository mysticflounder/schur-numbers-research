// Finds the refinement tree for the three-insertion certificate.
// Usage: search TABLES OUT [price-scale] [window-scale]
// OUT holds 24-bit little-endian tokens in depth-first order, one root for
// each number q = 0..23 of high members. Nothing here is trusted: emit.py
// and the Lean checker recompute every test.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <future>
#include <iostream>
#include <memory>
#include <vector>
using I = std::int64_t;
constexpr int N = 546, NW = 36, NB = 16, M = 23;
I goal[NB]; int lo[64], hi[64];
std::vector<I> price[NB], spill(4096);
int wa[NW], wb[NW], demand[NW];
std::int16_t single[64][NW], both[64][64][NW];
double priceScale = 0.5e6, windowScale = 1.5;

struct Cell { int id, m; };
using State = std::vector<Cell>;

// largest surplus over the blocks
I slack(const State& s) {
    I t = 0;
    for (std::size_t a = 0; a < s.size(); ++a) {
        auto [i, m] = s[a];
        t -= spill[64*i+i] * (m*(m-1)/2);
        for (std::size_t b = a+1; b < s.size(); ++b)
            t -= spill[64*i+s[b].id] * m * s[b].m;
    }
    I best = INT64_MIN;
    for (int b = 0; b < NB; ++b) {
        I u = -goal[b];
        for (auto [i, m] : s) u += price[b][32*i+m];
        best = std::max(best, u);
    }
    return t + best;
}
// least surplus over all windows, and where it occurs
std::pair<int,int> window(const State& s) {
    std::array<int,NW> t;
    for (int w = 0; w < NW; ++w) t[w] = -demand[w];
    for (std::size_t a = 0; a < s.size(); ++a) {
        auto [i, m] = s[a];
        int p = m*(m-1)/2;
        for (int w = 0; w < NW; ++w) t[w] += m*single[i][w] + p*both[i][i][w];
        for (std::size_t b = a+1; b < s.size(); ++b) {
            int q = m*s[b].m; const auto* x = both[i][s[b].id];
            for (int w = 0; w < NW; ++w) t[w] += q*x[w];
        }
    }
    int w = std::min_element(t.begin(), t.end()) - t.begin();
    return {t[w], w};
}
struct Node {
    int kind = 0, arg = 0;   // 0 price, 1 window, 2 split position
    long size = 1;
    std::vector<std::unique_ptr<Node>> kids;
};
State child(const State& s, int p, int k) {
    State t(s.begin(), s.begin()+p);
    if (k) t.push_back({2*s[p].id, k});
    if (s[p].m-k) t.push_back({2*s[p].id+1, s[p].m-k});
    t.insert(t.end(), s.begin()+p+1, s.end());
    return t;
}
long stuck = 0;
std::unique_ptr<Node> solve(const State& s, int depth) {
    auto n = std::make_unique<Node>();
    if (auto [t,w] = window(s); t < 0) { n->kind = 1; n->arg = w; return n; }
    if (slack(s) < 0) return n;
    double best = INFINITY; int pick = -1;
    auto range = [&](int p) {
        const int half = (hi[s[p].id]-lo[s[p].id]+1)/2;
        return std::pair{std::max(0,s[p].m-half), std::min(s[p].m,half)};
    };
    for (int p = 0; p < int(s.size()); ++p) {
        if (s[p].id >= 32) continue;
        double score = 0;
        auto [from,to] = range(p);
        for (int k = from; k <= to && score < best; ++k) {
            State t = child(s,p,k);
            const I x = slack(t);
            if (x < 0) continue;
            const int y = window(t).first;
            if (y >= 0) score += std::exp(std::min(x/priceScale, y/windowScale));
        }
        if (score < best) { best = score; pick = p; }
    }
    if (pick < 0) { __atomic_add_fetch(&stuck,1,__ATOMIC_RELAXED); return n; }
    n->kind = 2; n->arg = pick;
    auto [from,to] = range(pick);
    std::vector<std::future<std::unique_ptr<Node>>> jobs;
    for (int k = from; k <= to; ++k) {
        State t = child(s,pick,k);
        jobs.push_back(std::async(depth < 1 ? std::launch::async : std::launch::deferred,
                                  [t,depth]{ return solve(t,depth+1); }));
    }
    for (auto& j : jobs) { n->kids.push_back(j.get()); n->size += n->kids.back()->size; }
    return n;
}
std::ofstream out;
long tokens[3];
void token(int op, unsigned arg) {
    const unsigned t = op + 4*arg;
    if (t >> 24) std::abort();
    for (int i = 0; i < 3; ++i) out.put(char(t >> (8*i)));
    ++tokens[op];
}
void emit(const Node& n) {
    if (n.kind == 0) token(0,0);
    else if (n.kind == 1) token(1, wa[n.arg] + 32*wb[n.arg]);
    else { token(2,n.arg); for (auto& k : n.kids) emit(*k); }
}
int main(int argc, char** argv) {
    std::ifstream in(argv[1]);
    for (auto& g : goal) in >> g;
    for (int i = 0; i < 64; ++i) in >> lo[i] >> hi[i];
    for (auto& t : price) { t.resize(2048); for (auto& x : t) in >> x; }
    for (auto& x : spill) in >> x;
    if (!in) { std::cerr << "bad tables\n"; return 2; }
    if (argc > 3) priceScale = 1e6*std::atof(argv[3]);
    if (argc > 4) windowScale = std::atof(argv[4]);
    int w = 0;
    for (int a = 8; a < 16; ++a) for (int b = a+1; b <= 16; ++b, ++w) {
        const int l = N*a/16+1, r = std::min(N-1,N*b/16); wa[w] = a; wb[w] = b;
        demand[w] = r-l+1-5;   // at most five high sites are free
        auto hit = [&](int x, int y) { return int(x <= r && l <= y); };
        for (int i = 2; i < 64; ++i) {
            single[i][w] = hit(lo[i],hi[i]) + hit(N-hi[i],N-lo[i])
                         + hit(2*lo[i],2*hi[i]) + hit((lo[i]+1)/2,hi[i]/2);
            for (int j = 2; j < 64; ++j)
                both[i][j][w] = hit(std::max(0,lo[j]-hi[i]),hi[j]-lo[i])
                              + hit(lo[i]+lo[j],hi[i]+hi[j]);
        }
    }
    out.open(argv[2], std::ios::binary);
    long nodes = 0;
    for (int q = 0; q <= M; ++q) {
        State s;
        if (q < M) s.push_back({2,M-q});
        if (q) s.push_back({3,q});
        auto n = solve(s,0); nodes += n->size; emit(*n);
    }
    std::cout << "nodes " << nodes << " stuck " << stuck << " price " << tokens[0]
              << " window " << tokens[1] << " split " << tokens[2] << '\n';
    return stuck != 0;
}
