// Finds the refinement tree for the size-25 certificate from tables.py output.
// Usage: search TABLES OUT [price-scale] [window-scale]
// OUT holds 24-bit little-endian tokens in depth-first order, one root for
// each number q = 1..24 of high members. Nothing here is trusted: emit.py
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
constexpr int N = 546, H = 273, NW = 136;
I goal[2]; int lo[64], hi[64];
std::vector<I> price[2], spill(4096), block(256);
int wl[NW], wr[NW], wa[NW], wb[NW], demand[NW];
std::int16_t single[64][NW], both[64][64][NW];
double priceScale = 0.5e6, windowScale = 1.5;

struct Cell { int id, m; };
using State = std::vector<Cell>;

I slack(const State& s, int j) {
    I t = -goal[j];
    for (std::size_t a = 0; a < s.size(); ++a) {
        auto [i, m] = s[a];
        t += price[j][32*i+m] - spill[64*i+i] * (m*(m-1)/2);
        for (std::size_t b = a+1; b < s.size(); ++b)
            t -= spill[64*i+s[b].id] * m * s[b].m;
    }
    return t;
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
struct Repeat { I charge = 0; int p = 0, n = 0, r = 0, s = 0; };
Repeat repeats(const State& st) {
    Repeat best;
    int low = 0;
    while (low < int(st.size()) && st[low].id != 3 && hi[st[low].id] < H) ++low;
    for (int p = 0; p < low; ++p) {
        std::vector<int> a, b;
        for (int e = p; e < low; ++e) {
            auto [i, m] = st[e];
            for (int j = 0; j < m; ++j) { a.push_back(lo[i]+j); b.push_back(hi[i]-m+1+j); }
            const int k = a.size();
            const I least = block[16*((lo[st[p].id]-1)/17) + (hi[i]-1)/17];
            for (int r = 1; r < k; ++r) {
                I span = 0, close = r*k - r*(r+1)/2;
                for (int t = 0; t < k; ++t)
                    span += I(b[k-1-t]-a[t]) * std::max(0, std::min(r,k-1-t)-t);
                int s = 0;
                for (int c = 1; c < 128; ++c) {
                    I d = std::max<I>(0, close - c*(c-1));
                    if (span < d*(d-1)/2 + close) s = c; else break;
                }
                if (s * least > best.charge) best = {s*least, p, e-p+1, r, s};
            }
        }
    }
    return best;
}
struct Node {
    int kind = 0, arg = 0;   // 0 price j, 1 window, 2 split position
    Repeat rep; bool useful = false;
    I need = 0;              // largest charge some leaf below requires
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
std::unique_ptr<Node> solve(const State& s, I charge, int depth) {
    auto n = std::make_unique<Node>();
    const I a = slack(s,0), b = slack(s,1);
    const I least = std::min(a,b);
    if (least < charge) {
        n->arg = a <= b ? 0 : 1;
        n->need = std::max<I>(0, least+1);
        return n;
    }
    if (auto [t,w] = window(s); t < 0) { n->kind = 1; n->arg = w; return n; }
    n->rep = repeats(s);
    charge = std::max(charge, n->rep.charge);
    if (least < charge) { n->arg = a <= b ? 0 : 1; n->need = least+1; return n; }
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
            const I x = std::min(slack(t,0),slack(t,1)) - charge;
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
        jobs.push_back(std::async(depth < 2 ? std::launch::async : std::launch::deferred,
                                  [t,charge,depth]{ return solve(t,charge,depth+1); }));
    }
    for (auto& j : jobs) {
        n->kids.push_back(j.get());
        n->need = std::max(n->need, n->kids.back()->need);
        n->size += n->kids.back()->size;
    }
    return n;
}
std::ofstream out;
long tokens[4];
void token(int op, unsigned arg) {
    const unsigned t = op + 4*arg;
    if (t >> 24) std::abort();
    for (int i = 0; i < 3; ++i) out.put(char(t >> (8*i)));
    ++tokens[op];
}
void emit(const Node& n, I charge) {
    if (n.need > charge) {
        if (n.rep.charge > charge) {
            charge = n.rep.charge;
            token(3, n.rep.p + 32*(n.rep.n + 32*(n.rep.r + 32*n.rep.s)));
        }
    }
    if (n.kind == 0) { if (n.need > charge) std::abort(); token(0,n.arg); }
    else if (n.kind == 1) token(1, wa[n.arg] + 32*wb[n.arg]);
    else { token(2,n.arg); for (auto& k : n.kids) emit(*k,charge); }
}
int main(int argc, char** argv) {
    std::ifstream in(argv[1]);
    in >> goal[0] >> goal[1];
    for (int i = 0; i < 64; ++i) in >> lo[i] >> hi[i];
    for (auto& t : price) { t.resize(2048); for (auto& x : t) in >> x; }
    for (auto& x : spill) in >> x;
    for (auto& x : block) in >> x;
    if (!in) { std::cerr << "bad tables\n"; return 2; }
    if (argc > 3) priceScale = 1e6*std::atof(argv[3]);
    if (argc > 4) windowScale = std::atof(argv[4]);
    int w = 0;
    for (int a = 0; a < 16; ++a) for (int b = a+1; b <= 16; ++b, ++w) {
        const int l = wl[w] = N*a/16+1, r = wr[w] = std::min(N-1,N*b/16); wa[w] = a; wb[w] = b;
        demand[w] = r-l+1-(l <= H && H <= r);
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
    std::vector<std::future<std::unique_ptr<Node>>> jobs;
    for (int q = 1; q <= 24; ++q) {
        State s;
        if (q < 24) s.push_back({2,24-q});
        s.push_back({3,q});
        jobs.push_back(std::async(std::launch::async,[s]{ return solve(s,0,0); }));
    }
    long nodes = 0;
    for (auto& j : jobs) { auto n = j.get(); nodes += n->size; emit(*n,0); }
    std::cout << "nodes " << nodes << " stuck " << stuck << " price " << tokens[0]
              << " window " << tokens[1] << " split " << tokens[2]
              << " repeat " << tokens[3] << '\n';
    return stuck != 0;
}
