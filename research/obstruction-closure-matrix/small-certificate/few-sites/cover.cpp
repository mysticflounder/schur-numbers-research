// Covering tree for the low terminal sites when at most four terminal sites are below 546.
// Usage: cover H M GAMMA CAP [OUT]. The four entries are H sites in [1,136] and 4-H in [137,272]; entry 272
// also stands for "no site", since no two sites of [274,545] differ by 272.
// Token (4 bytes): pattern index, or 2^30 + 1024 u + v: remove u+v, |u-v|, and u/2 when u = v (u, v pinned, not 272).
// A pattern is an interval of w residues with w F > 69 m, F = 258, 259, 260, 262, 268 for H = 0..4; its good set is {d : w <= j d mod m <= m - w} and 272.
#include <bits/stdc++.h>
using namespace std; typedef array<uint64_t,5> B;
static inline B an(const B&a,const B&b){B r;for(int i=0;i<5;i++)r[i]=a[i]&b[i];return r;}
static inline B nd(const B&a,const B&b){B r;for(int i=0;i<5;i++)r[i]=a[i]&~b[i];return r;}
static inline int pc(const B&a){int s=0;for(auto x:a)s+=__builtin_popcountll(x);return s;}
static inline int pand(const B&a,const B&b){int s=0;for(int i=0;i<5;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
static inline void st(B&b,int x){b[x/64]|=1ull<<(x%64);}
static inline int low(const B&a){for(int i=0;i<5;i++)if(a[i])return 64*i+__builtin_ctzll(a[i]);return -1;}
struct C{B b;int c;};typedef vector<C> S;
struct P{B g;int m,j,w;};vector<P> G;
double T[280][7];vector<uint32_t> out;long pats=0,cleans=0,cap;int maxd=0;
void go(S s,int dep){
 if((long)out.size()>cap){printf("CAPPED\n");exit(1);} maxd=max(maxd,dep);
 for(bool again=1;again;){again=0;vector<int>pin;for(auto&c:s)if(pc(c.b)==1&&low(c.b)!=272)pin.push_back(low(c.b));
  for(size_t i=0;i<pin.size()&&!again;i++)for(size_t k=0;k<=i&&!again;k++){int u=pin[i],v=pin[k];B x{};auto f=[&](int z){if(z>0&&z<272)st(x,z);};
   f(u+v);f(abs(u-v));if(u==v&&u%2==0)f(u/2);bool hit=0;for(auto&c:s)hit|=pand(c.b,x)>0;
   if(hit){out.push_back(1u<<30|u*1024|v);cleans++;for(auto&c:s){c.b=nd(c.b,x);if(!pc(c.b))return;}again=1;}}}
 int n=s.size(),best=-1;double bs=1e300;double suf[9];suf[n]=1;int sz[8];for(int i=0;i<n;i++)sz[i]=pc(s[i].b);for(int i=n;i--;)suf[i]=suf[i+1]*T[sz[i]][s[i].c];
 for(size_t p=0;p<G.size();p++){double sum=0,pre=1;bool prog=0;int outs=0;for(int i=0;i<n&&pre>0;i++){int in=pand(s[i].b,G[p].g);prog|=in&&in<sz[i];outs+=(in<sz[i])*(in?1:s[i].c>0);if(in<sz[i])for(int j=1;j<=s[i].c;j++)sum+=pre*T[sz[i]-in][j]*T[in][s[i].c-j]*suf[i+1];pre*=T[in][s[i].c];if(sum>=bs)break;}
  if(sum<bs&&(prog||!outs)){bs=sum;best=p;if(sum==0)break;}}
 // no progress if the pattern leaves the state unchanged
 pats++;out.push_back(best);S pre;vector<S>ch;
 for(int i=0;i<n;i++){B in=an(s[i].b,G[best].g),o=nd(s[i].b,G[best].g);int ni=pc(in),no=pc(o);
  if(no)for(int j=1;j<=s[i].c;j++){if(j<s[i].c&&!ni)continue;S t=pre;if(s[i].c>j)t.push_back({in,s[i].c-j});t.push_back({o,j});for(int l=i+1;l<n;l++)t.push_back(s[l]);ch.push_back(t);}
  if(!ni)break;pre.push_back({in,s[i].c});}
 if(ch.size()==1&&ch[0].size()==s.size()){bool same=1;for(int i=0;i<n;i++)same&=ch[0][i].b==s[i].b;if(same){printf("STUCK:");for(auto&c:s)printf(" %d(%d)x%d",low(c.b),pc(c.b),c.c);puts("");exit(2);}}
 for(auto&t:ch)go(t,dep+1);
}
int main(int argc,char**v){int H=atoi(v[1]),M=atoi(v[2]);double gam=atof(v[3]);cap=atol(v[4]);int F=array<int,5>{258,259,260,262,268}[H];
 for(int n=0;n<280;n++)for(int c=0;c<7;c++){double r=1;for(int i=0;i<c;i++)r*=double(n+i)/(i+1);T[n][c]=c==0?1:n==0?0:pow(r,gam);}
 vector<P>a;for(int m=2;m<=M;m++)for(int j=1;2*j<=m;j++)if(gcd(j,m)==1){int w=69*m/F+1;B g{};st(g,272);for(int d=1;d<272;d++){int r=j*d%m;if(r>=w&&r+w<=m)st(g,d);}if(pc(g)>1)a.push_back({g,m,j,w});}
 stable_sort(a.begin(),a.end(),[](auto&x,auto&y){return pc(x.g)>pc(y.g);});for(auto&p:a){bool ok=1;for(auto&q:G)if(pc(nd(p.g,q.g))==0){ok=0;break;}if(ok)G.push_back(p);}
 B x{},y{};for(int d=1;d<=272;d++)st(d<=136?x:y,d);S s;if(H)s.push_back({x,H});if(H<4)s.push_back({y,4-H});go(s,0);
 printf("h=%d M=%d gam=%.2f patterns=%zu tokens=%zu clean=%ld depth=%d\n",H,M,gam,G.size(),out.size(),cleans,maxd);
 if(argc>5){ofstream o(v[5],ios::binary);o.write((char*)out.data(),4*out.size());ofstream q(string(v[5])+".pat");for(auto&p:G)q<<p.m<<" "<<p.j<<" "<<p.w<<"\n";}
}
