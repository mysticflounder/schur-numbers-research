// Folded NoFive tests. A mask records which multipliers have one given triple.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <utility>
using namespace std;
constexpr int N=546, H=N/2, MAXS=14;
constexpr int fold(int x) {return min(x,N-x);}
using Mask=bitset<192>;
Mask occurs[274][274][2], all;
int mult[192];
void init() {
    int m=0;
    for(int u=1;u<273;u++) if (gcd(u,N)<=3) {
        all.set(m); mult[m]=u;
        int lab[162];
        for (int i=1;i<=161;i++) lab[i]=fold(i*u%N);
        auto add=[&](int a,int b,int z){
            if (a>b) swap(a,b);
            if (fold(a+b)==z) occurs[a][b][0].set(m);
            else { assert(b-a==z); occurs[a][b][1].set(m); }
        };
        for(int x=1;x<=80;x++) for(int y=x;x+y<=161;y++) {
            int a=lab[x],b=lab[y],z=lab[x+y];
            add(a,b,z); add(a,z,b); add(b,z,a);
        }
        ++m;
    }
    assert(m==180);
}

// A candidate collects actual sites that must share one colour.
struct Cand { const Mask* mask; int site[4]; };
struct Assumptions {
    int cls[N], next[N], stamp[N], tick, joins;
    void reset() {
        iota(cls,cls+N,0); iota(next,next+N,0);
        fill(stamp,stamp+N,0); tick=joins=0;
    }
    void unite(int x,int y) {
        x=cls[x]; y=cls[y];
        if(x==y) return;
        ++joins;
        int p=y;
        do {cls[p]=x; p=next[p];} while(p!=y);
        swap(next[x],next[y]);
    }
    bool possible(const Cand& q,int* buf,int &cnt) {
        ++tick; cnt=0;
        for (int x:q.site) if (stamp[x]!=tick) {
            int p=x;
            do {buf[cnt++]=p; stamp[p]=tick; p=next[p];} while(p!=x);
        }
        for(int i=0;i<cnt;i++) for(int j=i;j<cnt;j++) {
            int v=buf[i]+buf[j];
            if(v<N && stamp[v]==tick) return false;
        }
        return true;
    }
};
struct Problem {
    int s;
    int labels[MAXS], endpoint[MAXS];
    int idx[274];
    Cand candidates[MAXS*MAXS*2];
    int count;
    Assumptions a;

    void build() {
        count=0;
        for (int i=0;i<s;i++) for(int j=i;j<s;j++) {
            int x=labels[i], y=labels[j];
            if(x>y) swap(x,y);
            for(int k=0;k<2;k++) {
                int z=(k==0 ? fold(x+y) : y-x);
                if(!z) continue;
                int h=idx[z];
                if (h>=0 && h<j) continue; // three splits: take first two indices
                const Mask& m=occurs[x][y][k];
                if(m.none()) continue;
                candidates[count++]={&m,{endpoint[i],endpoint[j],
                         h>=0?endpoint[h]:z, h>=0?endpoint[h]:N-z}};
            }
        }
    }
    // A candidate may not contain both ends of any split. If classes are
    // merged, include the entire known equality class before testing.
    bool possible(const Cand& q) {
        int buf[N],n;
        if(!a.possible(q,buf,n)) return false;
        for(int i=0;i<n;i++) {
            int x=buf[i];
            if(idx[fold(x)]>=0 && a.stamp[N-x]==a.tick) return false;
        }
        return true;
    }
    // 0 = a multiplier is uncovered, 1 = equality propagation suffices,
    // 2 = retained. All D choices, on the same original colouring.
    int screen(const int* A,const int* D,int d) {
        s=4+d;
        fill(idx,idx+274,-1);
        for(int i=0;i<4;i++) { labels[i]=fold(A[i]); endpoint[i]=N-A[i]; }
        for(int i=0;i<d;i++) labels[4+i]=D[i];
        for(int i=0;i<s;i++) {assert(idx[labels[i]]<0);idx[labels[i]]=i;}
        a.reset();
        int prior;
        do {
            prior=a.joins;
            for(int bits=0;bits<(1<<d);bits++) {
                for(int i=0;i<d;i++) endpoint[4+i]=bits>>i&1 ? N-D[i]:D[i];
                build();
                Mask cover, multi;
                int n=0;
                for(int i=0;i<count;i++) if(possible(candidates[i])) {
                    const Mask &m=*candidates[i].mask;
                    multi|=cover&m; cover|=m;
                    candidates[n++]=candidates[i];
                }
                if(cover!=all) return a.joins?1:0;
                if(multi!=all) for(int i=0;i<n;i++) if((*candidates[i].mask & ~multi).any()) {
                    auto &q=candidates[i];
                    for(int j=1;j<4;j++) a.unite(q.site[0],q.site[j]);
                }
            }
        } while(a.joins>prior);
        return 2;
    }
};
static Problem prob;
static int counts[11][3];
int main(int argc,char **argv) {
    init();
    int stride=argc>1?atoi(argv[1]):1;
    char row[512]; int anum=0;
    while (fgets(row,sizeof(row),stdin)) {
        if (anum++%stride) continue;
        int a[4],p[10],np=0;
        char *q=row;
        for(int &x:a) x=strtol(q,&q,10);
        while (*q==' ') p[np++]=strtol(q,&q,10);
        bool central=find(a,a+4,182)!=a+4 || find(a,a+4,364)!=a+4;
        for(int mask=1;mask<(1<<np);mask++) {
            int d=popcount(unsigned(mask));
            if(d<2) continue;
            int D[10],i=0;
            for(int j=0;j<np;j++) if(mask>>j&1) D[i++]=p[j];
            if(!central && find(D,D+d,182)==D+d) continue;
            int r=prob.screen(a,D,d);
            ++counts[d][r];
            if (r==2) {
                for(int x:a) printf("%d ",x);
                for(int j=0;j<d;j++) printf("%d%c",D[j],j+1==d?'\n':' ');
            }
        }
    }
    for(int d=2;d<=10;d++) {
        auto &r=counts[d];
        if(r[0]+r[1]+r[2]) fprintf(stderr,"s=%d checked %d excluded before/after joins %d/%d retained %d\n",
            d+4,r[0]+r[1]+r[2],r[0],r[1],r[2]);
    }
}
