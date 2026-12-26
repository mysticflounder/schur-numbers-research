// Emit A followed by all doubly blocked labels P, after the progression tests.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
constexpr int N=546;
using U=uint64_t;
struct Count {
    U n=0, sizes[11]={}, subs[11]={};
    void add(int p, bool central) {
        ++n;
        ++sizes[p];
        for (int j=1; j<(1<<p); ++j) {
            if (!central && !(j&1)) continue; // any fixed mandatory label
            int d=popcount(unsigned(j));
            if (d>=2) ++subs[d];
        }
    }
    void print(const char *title) {
        fprintf(stderr,"%s %llu sets\n",title,(unsigned long long)n);
        for(int d=2;d<=10;d++) if (sizes[d]||subs[d])
            fprintf(stderr,"  P=%d: %llu sets; s=%d: %llu supports with A\n",
                d,(unsigned long long)sizes[d],4+d,(unsigned long long)subs[d]);
    }
};
static int blocked[546], marks[546], epoch;
static Count all, hit;
static U visits;
static void test(array<int,4> a) {
    ++visits;
    ++epoch;
    bool even=false, third=false;
    for (int x:a) {
        if (x==273 || marks[N-x]==epoch) return;
        if (x<=322 && x%2==0) even=true;
        if (x<=483 && x%3==0) third=true;
        marks[x]=epoch;
    }
    array<int,20> p{};
    int k=0;
    auto block=[&](int x) {
        if (x>=546 || x==273 || blocked[x]==epoch || marks[x]==epoch || marks[N-x]==epoch) return;
        if (blocked[N-x]==epoch) p.at(k++)=min(x,N-x);
        blocked[x]=epoch;
    };
    for (int i=0;i<4;i++) {
        int x=a[i];
        if (!(x&1)) block(x/2);
        for (int j=0;j<=i;j++) {
            int s=x+a[j];
            if (s<546 && marks[s]==epoch) return;
            block(s);
            if (j<i) block(x-a[j]);
        }
    }
    bool central=marks[182]==epoch || marks[364]==epoch;
    if (k<2 || (!central && !(blocked[182]==epoch && blocked[364]==epoch))) return;
    all.add(k,central);
    if (!(a[0]<=161 && even && third)) return;
    hit.add(k,central);
    sort(p.begin(),p.begin()+k);
    for(int x:a) printf("%d ",x);
    for(int i=0;i<k;i++) printf("%d%c",p[i],i+1==k?'\n':' ');
}
static bool special(int x) {return x==91 || x==182 || x==364;}
static bool pair182(int x,int y) {return x+y==182 || y-x==182;}
int main() {
    for (int a=1;a<=542;a++) for (int b=a+1;b<=543;b++) {
        bool ab=special(a)||special(b)||pair182(a,b);
        for (int c=b+1;c<=544;c++) {
            if (ab || special(c) || pair182(a,c) || pair182(b,c)) {
                for(int d=c+1;d<=545;d++) test({a,b,c,d});
            } else {
                for (int d:{182-c,182-b,182-a,91,182,182+a,182+b,182+c,364}) {
                    if (d<=c || d>545) continue;
                    // With c outside the special set, duplicates can occur only
                    // when one of a,b,c is 91 or 182, already excluded above.
                    test({a,b,c,d});
                }
            }
        }
    }
    fprintf(stderr,"visited %llu distinct terminal quadruples\n",(unsigned long long)visits);
    all.print("without AP"); hit.print("with AP");
}
