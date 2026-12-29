// Adaptive certificate for the exchange bound: no marking of n of the K-1 sites survives.
// search BOUNDS K n sharp grid mode s1 s2 s3 pen cap flags OUTPUT
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=546;
int lo[64],hi[64],G,sharp,NO,NW; double s1,s2; long cap;
struct Win{int l,r;bool ex;int a,b;}; vector<Win> W;
typedef vector<short> V;
V one[2][64], two[64][64]; // one[0]: any member; one[1]: extra exception tokens of an unmarked member (exchange only)
V dem;
struct Cell{int id,m;};
struct State{vector<Cell> c[2];}; // 0 unmarked, 1 marked
int hit(int x,int l,int r){return l<=x&&x<=r;}
extern bool FL[4];
void init(){
  for(int a=0;a<G;a++)for(int b=a+1;b<=G;b++)W.push_back({N*a/G+1,min(N-1,N*b/G),false,a,b});
  NO=W.size();
  for(int a=G/2;a<G;a++)for(int b=a+1;b<=G;b++)W.push_back({N*a/G+1,min(N-1,N*b/G),true,a,b});
  NW=W.size(); dem.resize(NW);
  for(int w=0;w<NW;w++){auto [l,r,e,wa,wb]=W[w];dem[w]=(r-l+1-(l<=273&&273<=r))*(e?2:1);}
  for(int i=2;i<64;i++){one[0][i].resize(NW);one[1][i].resize(NW);
    for(int w=0;w<NW;w++){auto [l,r,e,wa,wb]=W[w];int best=0;
      auto f=[&](int x){return hit(x,l,r)+hit(N-x,l,r)+hit(2*x,l,r)+(x%2==0&&hit(x/2,l,r));};
      if(sharp&&!FL[2])for(int x=lo[i];x<=hi[i];x++){if(x!=273)best=max(best,f(x));}
      else{auto h=[&](int x,int y){return int(x<=r&&l<=y);};best=h(lo[i],hi[i])+h(N-hi[i],N-lo[i])+h(2*lo[i],2*hi[i])+h((lo[i]+1)/2,hi[i]/2);}
      one[0][i][w]=best;
      one[1][i][w]=e?int(lo[i]<=r&&l<=hi[i]&&lo[i]>273)+int(lo[i]>273&&hi[i]>l):0;
      (void)0;}
    for(int j=i;j<64;j++){two[i][j].resize(NW);
      for(int w=0;w<NW;w++){auto [l,r,e,wa,wb]=W[w];int L=min(lo[i],lo[j]),best;
        int a=lo[i],b=hi[i],c=lo[j],d=hi[j]; if(a>c){swap(a,c);swap(b,d);}
        int df=int(max(0,c-b)<=r&&l<=d-a), sm=int(a+c<=r&&l<=b+d);
        best=df+sm; if(sharp&&best==2&&!(max(c,l+a)<=min(d,r-a)))best=1; (void)L;
        two[i][j][w]=best;}
    }}
  for(int i=2;i<64;i++)for(int j=2;j<i;j++)two[i][j]=two[j][i];
}

int M,n_,mode; double s3,pen; int q,h,full;
double tau,gam;vector<double> ex(20000);
struct St{vector<Cell> a,j;};
void add(vector<int>&t,const vector<Cell>&s,Cell c,int sign,int skip,int from){
  int p=c.m*(c.m-1)/2;const short*o=one[0][c.id].data(),*k=two[c.id][c.id].data();
  for(int w=from;w<NW;w++)t[w]+=sign*(c.m*o[w]+p*k[w]);
  for(int j=0;j<(int)s.size();j++){if(j==skip)continue;int f=sign*c.m*s[j].m;const short*z=two[c.id][s[j].id].data();
    for(int w=from;w<NW;w++)t[w]+=f*z[w];}
}
// t: ordinary and exchange margins. f[w]: A-only margin on the full high window, once
int avail(const vector<Cell>&a,int id){int s=0;for(auto c:a){int x=c.id,y=id;while(x>y)x/=2;while(y>x)y/=2;if(x==y)s+=c.m;}return s;}
// unmarked high members that can supply an exception in exchange window w
ofstream out;
void token(unsigned op,unsigned g){unsigned x=op+4*g;if(x>>24)abort();for(int i=0;i<3;i++)out.put(char(x>>(8*i)));}
bool FL[4];bool getenv2(int i){return FL[i];}
void allow(const St&s,int*x){
  for(int w=NO;w<NW;w++){int l=W[w].l,r=W[w].r,a=0,b=0;
    for(auto c:s.a){if(lo[c.id]<=273)continue; if(lo[c.id]<=r&&l<=hi[c.id])a+=c.m; if(hi[c.id]>l)b+=c.m;}
    for(auto c:s.j){if(lo[c.id]<=273)continue; if(l<=lo[c.id]&&hi[c.id]<=r)a-=c.m; if(lo[c.id]>l)b-=c.m;}
    x[w-NO]=getenv2(0)?2*(q-h):min(q-h,a)+min(q-h,b);}
}
bool contain(const St&s){if(FL[1])return true;for(auto c:s.j)if(c.m>avail(s.a,c.id))return false;return true;}
long nodes,lO,lX,lE,lC,splA,splJ,stuck;int maxd;
struct Mar{int a,b,e;};
Mar mar(const vector<int>&t,int hitsA){return {*min_element(t.begin(),t.begin()+NO),*min_element(t.begin()+NO,t.end()),hitsA-2*272+n_*(n_+3)/2+2*q+272};}
// hitsA = tokens of A on the full high window
int hits(const vector<int>&t,const vector<int>&ja){return 0;}
void solve(const St&s,const vector<int>&t,const vector<int>&tj,int depth){
  // t = A part minus demand on every window; tj = J part on exchange windows
  if(++nodes>cap)return;maxd=max(maxd,depth);
  int X0[600];auto M3=[&](const St&s,const vector<int>&t,const vector<int>&tj){allow(s,X0);int a=1e9,b=1e9;for(int w=0;w<NO;w++)a=min(a,t[w]);
    for(int w=NO;w<NW;w++)b=min(b,t[w]+tj[w]+X0[w-NO]);int e=t[full]+n_*(n_+3)/2+2*q;return Mar{a,b,e};};
  Mar m=M3(s,t,tj);
  if(m.a<0){for(int w=0;w<NO;w++)if(t[w]==m.a){token(0,W[w].a+64*W[w].b);break;}lO++;return;}  if(m.b<0){for(int w=NO;w<NW;w++)if(t[w]+tj[w]+X0[w-NO]==m.b){token(1,W[w].a+64*W[w].b);break;}lX++;return;} if(!contain(s)){lC++;return;}
  bool coarse=false;for(auto c:s.a)if(c.id<mode)coarse=true;
  double best=INFINITY;bool J=false;int bp=-1;vector<St>bk;vector<vector<int>>bt;
  for(int L=0;L<2;L++){if(L&&coarse)continue;const auto&v=L?s.j:s.a;
   for(int p=0;p<(int)v.size();p++){Cell z=v[p];if(z.id>=32||(coarse&&z.id>=mode))continue;
    vector<int>base=L?tj:t;add(base,v,z,-1,p,L?NO:0);
    St r=s;auto&rv=L?r.j:r.a;rv.erase(rv.begin()+p);
    int h0=(hi[z.id]-lo[z.id]+1)/2,h1=h0;double score=0;vector<St>K;vector<vector<int>>T;
    for(int k=max(0,z.m-h1);k<=min(z.m,h0)&&score<best;k++){
      St u=r;auto&uv=L?u.j:u.a;vector<int>x=base;
      if(k){Cell y{2*z.id,k};add(x,uv,y,1,-1,L?NO:0);uv.push_back(y);}
      if(z.m-k){Cell y{2*z.id+1,z.m-k};add(x,uv,y,1,-1,L?NO:0);uv.push_back(y);}
      Mar g=L?M3(u,t,x):M3(u,x,tj);
      if(g.a>=0&&g.b>=0&&contain(u)){double z=0;const auto&X=L?t:x;const auto&Y=L?x:tj;for(int w=0;w<NO;w++)z+=ex[min(9999,max(0,X[w]))];for(int w=NO;w<NW;w++)z+=ex[10000+min(9999,X[w]+Y[w]+X0[w-NO])];score+=pow(z,-s3);}else score+=pen;
      K.push_back(u);T.push_back(x);}
    if(score<best){best=score;J=L;bp=p;bk=K;bt=T;}}}
  if(bp<0){stuck++;return;}
  (J?splJ:splA)++;
  {const auto&v=J?s.j:s.a;int pos=0;for(auto c:v)pos+=lo[c.id]<lo[v[bp].id];token(J?3:2,pos);}
  for(size_t i=0;i<bk.size();i++)J?solve(bk[i],t,bt[i],depth+1):solve(bk[i],bt[i],tj,depth+1);
}
int main(int c,char**v){ifstream f(v[1]);for(int i=0;i<64;i++)f>>lo[i]>>hi[i];
  M=atoi(v[2])-1;n_=atoi(v[3]);sharp=atoi(v[4]);G=atoi(v[5]);mode=atoi(v[6]);s1=atof(v[7]);s2=atof(v[8]);s3=atof(v[9]);pen=atof(v[10]);cap=atol(v[11]);for(int i=0;i<4;i++)FL[i]=v[12][i]=='1';init();out.open(v[13],ios::binary);
  for(int i=0;i<10000;i++){ex[i]=exp(-i/s1);ex[10000+i]=exp(-i/s2);}
  // exchange windows need |I| from A and |I| from J: put |I| in each part
  for(int w=NO;w<NW;w++)dem[w]/=2; for(int w=NO;w<NW;w++)if(W[w].l==274&&W[w].r==545)full=w;
  int m=M,n=n_;vector<long>per;
  for(q=FL[3]?0:1;q<=m;q++){for(h=max(0,n-(m-q));h<=min(q,n);h++){
    auto tau=[](int z){return z*(z+1)/2;};
    for(int s0=0;s0<=m-q;s0++)for(int b0=0;b0<=min(s0,n-h);b0++){
    if((m-n)-(q-h)-(s0-b0)<0)continue;
    long b=nodes;St s;vector<int>t(NW),tj(NW);for(int w=0;w<NW;w++){t[w]=-dem[w];tj[w]=w>=NO?-dem[w]:0;}
    int A[3]={s0,m-q-s0,q},B[3]={b0,n-h-b0,h},ID[3]={4,5,3};
    for(int b=0;b<3;b++){if(A[b]){Cell y{ID[b],A[b]};add(t,s.a,y,1,-1,0);s.a.push_back(y);}
      if(B[b]){Cell y{ID[b],B[b]};add(tj,s.j,y,1,-1,NO);s.j.push_back(y);}}
    if(t[full]+tj[full]+2*(q-h)<0)continue;
    solve(s,t,tj,0);per.push_back(nodes-b);if(getenv("PER"))cerr<<q<<" "<<h<<" "<<s0<<" "<<b0<<" "<<nodes-b<<"\n";if(nodes>cap)break;}
    if(nodes>cap)break;}if(nodes>cap)break;}
  cout<<v[12]<<" K="<<m+1<<" n="<<n<<" sharp="<<sharp<<" g="<<G<<" mode="<<mode<<" s="<<s1<<","<<s2<<","<<s3<<" pen="<<pen<<" nodes="<<nodes<<(nodes>cap?" CAPPED":"")<<" stuck="<<stuck<<" splitA="<<splA<<" splitJ="<<splJ<<" ord="<<lO<<" early="<<lE<<" exch="<<lX<<" cont="<<lC<<" depth="<<maxd<<" roots="<<per.size()<<endl;}
