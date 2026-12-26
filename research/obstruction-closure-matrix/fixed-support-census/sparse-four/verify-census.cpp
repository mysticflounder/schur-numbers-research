// Independent enumeration by the 364 endpoint. For every low endpoint
// tested, check sum-freeness directly before accepting a double blocker.
#include <algorithm>
#include <array>
#include <cstdio>
using namespace std;

bool free_at(const array<int,5>& a, int z) {
    for(int x:a) {
        if (2*z==x) return false;
        for (int y:a) if(x+y==z || x+z==y) return false;
    }
    return true;
}
void test(array<int,5> a) {
    bool two=false,three=false;
    for(int x:a) {
        if (x%2==0 && x<=322) two=true;
        if (x%3==0 && x<=483) three=true;
    }
    if(!two || !three) return;
    for(int x:a) for(int y:a) for(int z:a) if(x+y==z) return;
    bool central=find(a.begin(),a.end(),182)!=a.end() ||
                 find(a.begin(),a.end(),364)!=a.end();
    if(!central && free_at(a,182)) return;

    // Collect potential low endpoints using the four sites of L below 546.
    // A 546 blocker would mean an opposite in A or the midpoint.
    int candidates[20], k=0;
    for(int i=0;i<4;i++) {
        if(a[i]%2==0) candidates[k++]=a[i]/2;
        for(int j=0;j<=i;j++) {
            candidates[k++]=a[i]+a[j];
            if(i>j) candidates[k++]=a[i]-a[j];
        }
    }
    int p[20], m=0;
    for(int j=0;j<k;j++) {
        int z=candidates[j];
        if(z>=273 || find(a.begin(),a.end(),546-z)!=a.end()) continue;
        // Sum-freeness of the input and construction of z exclude z in A.
        if(!free_at(a,546-z) && !free_at(a,z)) p[m++]=z;
    }
    if(m<2) return;
    sort(p,p+m);
    m=int(unique(p,p+m)-p);
    if(m<2 || (!central && find(p,p+m,182)==p+m)) return;
    for(int i=0;i<4;i++) printf("%d ",a[i]);
    for(int i=0;i<m;i++) printf("%d%c",p[i],i+1==m?'\n':' ');
}
int main() {
    // Unlike the main census, enumerate every fourth value. A must hit
    // [1,161] and have 182 or 364 present, or 364 blocked by a sum/difference.
    for (int x=1;x<=161;x++) for(int y=x+1;y<=543;y++) for(int z=y+1;z<=544;z++) {
        bool before=x==182 || x==364 || y==182 || y==364 || z==182 || z==364 ||
             x+y==364 || x+z==364 || y+z==364 || y-x==364 || z-x==364 || z-y==364;
        for(int w=z+1;w<=545;w++) {
            if (before || w==182 || w==364 ||
                x+w==364 || y+w==364 || z+w==364 ||
                w-x==364 || w-y==364 || w-z==364)
                test({x,y,z,w,546});
        }
    }
}
