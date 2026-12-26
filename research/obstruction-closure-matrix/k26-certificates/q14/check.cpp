// C++17. Verify the q=14 parity exclusions recorded in prices.txt.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int N = 546, H = N/2, K = H-1;
using I = std::int64_t;
using Counts = std::array<int,4>;
using Profile = std::array<std::array<int,15>,4>; // indices 1 through n[t]
constexpr I impossible = -(I{1} << 60);

void require(bool ok) {
    if (!ok) throw std::logic_error("invalid parity certificate");
}

struct Weight {
    int parity, cap, end, fall, rise;
    // Affine pieces apply outside the interval too, for the inversion correction.
    int f(int z) const { return std::min({rise*z,cap,end+fall*(N-z)}); }
    int actual(int z) const {
        return z > 0 && z < N && z%2 == parity ? f(z) : 0;
    }
};

std::vector<Weight> weights() {
    std::vector<Weight> out;
    for (int k : {0,1})
        for (int d : {272,300,340,370})
            for (int e : {90,150,210,250,d})
                if (d-e <= 274) out.push_back({k,d,e,e==d ? 0 : 1,1});
    for (int k : {0,1}) {
        for (int d : {35,65,105,155,205,255,300,355,430,546}) {
            out.push_back({k,d,d,0,1});
            out.push_back({k,d,0,1,546});
        }
        out.push_back({k,300,300,0,546});
    }
    require(out.size() == 80);
    return out;
}

struct Gap {
    int t,i,u,j;
    I sum = 0, slope = 0;
};

struct Bound {
    Counts n;
    std::vector<Gap> gaps;
    Profile sum{};
    I linear[4][15]{}, single[4][H]{}, end[2]{}, fall[2]{};
    I constant = 0;

    explicit Bound(Counts counts) : n(counts) {
        for (int t=0; t<4; ++t) for (int i=1; i<=n[t]; ++i)
            for (int u=t; u<4 && u/2==t/2; ++u)
                for (int j=t==u ? i+1 : 1; j<=n[u]; ++j)
                    gaps.push_back({t,i,u,j});
    }

    void add(const Weight& w, const Profile& last, int h) {
        for (int z=1; z<N; ++z) if (z!=H) constant -= w.actual(z);
        end[w.parity] += w.end;
        fall[w.parity] += w.fall;
        Profile anchor{};
        for (int t=0; t<4; ++t) {
            for (int i=1; i<=n[t]; ++i) {
                sum[t][i] += last[t][i];
                anchor[t][i] = (sum[t][i]+h/2)/h;
            }
            for (int x=1; x<=K; ++x) {
                int a = t<2 ? x : N-x;
                single[t][x] += w.actual(x) + w.actual(N-x);
                if (a%2==0) single[t][x] += w.actual(a/2);
            }
        }
        for (auto& g : gaps) {
            g.sum += std::abs(last[g.t][g.i]-last[g.u][g.j]);
            if ((g.t+g.u)%2 != w.parity) continue;
            int z = int((g.sum+h/2)/h);
            int a = w.f(z+1)-w.f(z);
            constant += w.f(z)-a*z;
            g.slope += a;
        }
        // Each argument is offset + s*x + v*y. Folded high labels have sign -1.
        auto support = [&](int t, int i, int u, int j, int offset, int s, int v) {
            if ((t+u)%2 != w.parity) return;
            int z = offset + s*anchor[t][i] + v*anchor[u][j];
            int a = w.f(z+1)-w.f(z);
            constant += w.f(z)+a*(offset-z);
            linear[t][i] += a*s;
            linear[u][j] += a*v;
        };
        for (int t=0; t<2; ++t) for (int i=1; i<=n[t]; ++i) {
            for (int u=t; u<2; ++u) for (int j=t==u ? i : 1; j<=n[u]; ++j)
                support(t,i,u,j,0,1,1);
            for (int u=2; u<4; ++u) for (int j=1; j<=n[u]; ++j) {
                support(t,i,u,j,N, 1,-1);
                support(t,i,u,j,N,-1,-1);
            }
        }
    }

    // Contribution a*x+b plus the single-site price if x completes the
    // prefix of type t in state k. Other types can occur on either side.
    std::pair<I,I> coefficients(Counts k, int t) const {
        I a = linear[t][k[t]], b = 0;
        for (const Gap& g : gaps) {
            if (g.t==t && g.i==k[t]) a += g.j<=k[g.u] ? g.slope : -g.slope;
            if (g.u==t && g.j==k[t]) a += g.i<=k[g.t] ? g.slope : -g.slope;
        }
        if (t<2) {
            for (int u=2; u<4; ++u) {
                a += fall[(t+u)%2]*k[u];
                b -= end[(t+u)%2]*k[u];
            }
        } else {
            for (int u=0; u<2; ++u) a -= fall[(t+u)%2]*(n[u]-k[u]);
        }
        return {a,b};
    }

    I maximize(Profile& result) const {
        int size=1;
        Counts step{};
        for (int t=0; t<4; ++t) {
            step[t]=size;
            size*=n[t]+1;
        }
        struct Move { int to,t; I a,b; };
        std::vector<Move> moves[2];
        // Descending destinations keep each predecessor in the previous layer.
        for (int d=size-1; d>0; --d) {
            Counts k{};
            for (int t=0; t<4; ++t) k[t]=d/step[t]%(1+n[t]);
            for (int t=0; t<4; ++t) if (k[t]) {
                auto [a,b]=coefficients(k,t);
                moves[t%2].push_back({d,t,a,b});
            }
        }
        std::vector<I> val(size,impossible);
        std::vector<unsigned char> pick(H*size);
        val[0]=0;
        for (int x=1; x<=K; ++x) for (auto mv : moves[x%2]) {
            int d=mv.to, t=mv.t;
            I old=val[d-step[t]];
            if (old==impossible) continue;
            I offer=old + mv.a*x + mv.b + single[t][x];
            if (offer>val[d]) {
                val[d]=offer;
                pick[x*size+d]=t+1;
            }
        }
        int d=size-1;
        for (int x=K; x>0; --x) if (pick[x*size+d]) {
            int t=pick[x*size+d]-1;
            result[t][d/step[t]%(1+n[t])]=x;
            d-=step[t];
        }
        require(d==0);
        return val.back()+constant;
    }
};

// Check the recovered maximizer directly against the original occurrence
// list, independent of the affine upper bounds. Midpoint hits may be counted.
I direct(const Profile& x, Counts n, const std::array<I,N>& price) {
    std::vector<int> sites;
    std::array<bool,H> seen{};
    for (int t=0; t<4; ++t) for (int i=1; i<=n[t]; ++i) {
        int v=x[t][i];
        require(v>x[t][i-1] && v<=K && v%2==t%2 && !seen[v]);
        seen[v]=true;
        sites.push_back(t<2 ? v : N-v);
    }
    I total=0;
    for (int z=1; z<N; ++z) if (z!=H) total-=price[z];
    for (int a : sites) {
        total+=price[a]+price[N-a];
        if (a%2==0) total+=price[a/2];
        for (int b : sites) {
            if (a>b) total+=price[a-b];
            if (a<=b && a+b<N) total+=price[a+b];
        }
    }
    return total;
}

int digit(char c) {
    if ('0'<=c && c<='9') return c-'0';
    require('a'<=c && c<='f');
    return c-'a'+10;
}
} // namespace

int main() {
    auto table=weights();
    bool excluded[12][15]{};
    int checked=0, after_count=0, left=0;
    int r,s;
    I expected;
    std::string ids;
    while (std::cin>>r>>s>>expected>>ids) {
        require(0<=r && r<=11 && 0<=s && s<=14 && !excluded[r][s]);
        require(ids.size()%2==0 && !ids.empty() && ids.size()<=270);
        Bound bound({11-r,r,14-s,s});
        Profile x{};
        for (int t=0; t<4; ++t) for (int i=1; i<=bound.n[t]; ++i)
            x[t][i]=(t<2 ? 12 : 120)+10*i+t%2;
        I score=0;
        std::array<I,N> price{};
        for (int h=1; h<=int(ids.size()/2); ++h) {
            int id=16*digit(ids[2*h-2])+digit(ids[2*h-1]);
            require(id<int(table.size()));
            Weight w=table[id];
            for (int z=1; z<N; ++z) price[z]+=w.actual(z);
            bound.add(w,x,h);
            score=bound.maximize(x);
            require(direct(x,bound.n,price)<=score);
        }
        require(score==expected && score<0);
        excluded[r][s]=true;
        ++checked;
    }
    require(std::cin.eof() && checked==58);
    for (r=0; r<=11; ++r) {
        std::cout<<"r="<<r<<" left";
        for (s=0; s<=14; ++s) {
            int o=r+s;
            if (2*o+2*o*(25-o)+25-o-s*(14-s)<272) continue;
            ++after_count;
            if (excluded[r][s]) continue;
            ++left;
            std::cout<<' '<<s;
        }
        std::cout<<'\n';
    }
    require(after_count==103 && left==45);
    std::cout<<"initial="<<after_count<<" verified="<<checked<<" left="<<left<<'\n';
}
