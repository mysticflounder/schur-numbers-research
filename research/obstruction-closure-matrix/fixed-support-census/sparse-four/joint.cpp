// Joint pullbacks. An occurrence of a split with two nonterminal
// endpoints may make its own choice. Keep every work-limit case.
#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cstdlib>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int N=546;
using Sites=bitset<N>;
using Rule=vector<int>;
int fold(int r) {return min(r,N-r);}
struct Component {
    Sites sites;
    vector<int> members;
    void add(int x) {if(!sites[x]) {sites.set(x);members.push_back(x);}}
    bool meets(const Component& c) const {return (sites&c.sites).any();}
    void join(const Component& c) {
        for(int x:c.members) add(x);
    }
};
struct Problem {
    bool split[274]={};
    int base[274]={}; // fixed actual endpoint, or zero
    vector<int> d;
    vector<Component> cand;
    map<vector<int>,int> ids;
    set<Rule> raw;
    vector<Rule> rules;
    int visits=0;
    bool limited=false;
    bool valid(const Component& c) const {
        for(int i:d) if(c.sites[i] && c.sites[N-i]) return false;
        for(int x:c.members) for(int y:c.members)
            if(x+y<N && c.sites[x+y]) return false;
        return true;
    }
    int index(int x,int y,int z) {
        Component m;
        for(int s:{x,y,z}) {
            m.add(s);
            if(!split[fold(s)]) m.add(N-s);
        }
        if(!valid(m)) return -1;
        sort(m.members.begin(),m.members.end());
        auto [it,fresh]=ids.emplace(m.members,int(cand.size()));
        if(fresh) cand.push_back(m);
        return it->second;
    }
    bool add_pull(int u) {
        vector<int> mixed,choice;
        int src[162];
        for(int i=1;i<=161;i++) {
            int r=fold(i*u%N);
            assert(r);
            src[i]=base[r]?base[r]:r;
            if(split[r]) {
                mixed.push_back(i);
                if(!base[r]) choice.push_back(i);
            }
        }
        vector<array<int,3>> triples;
        for(int i:mixed) for(int j:mixed) {
            if(i<=j && i+j<=161) triples.push_back({i,j,i+j});
            if(i<j && !split[fold(src[j-i])]) triples.push_back({i,j-i,j});
        }
        assert(choice.size()<20);
        for(int mask=0;mask<(1<<choice.size());mask++) {
            for(int j=0;j<int(choice.size());j++) {
                int &x=src[choice[j]],lo=fold(x);
                x=(mask>>j&1)?N-lo:lo;
            }
            Rule row;
            for(auto t:triples) {
                int h=index(src[t[0]],src[t[1]],src[t[2]]);
                if(h>=0) row.push_back(h);
            }
            if(row.empty()) return false;
            sort(row.begin(),row.end());
            row.erase(unique(row.begin(),row.end()),row.end());
            raw.insert(move(row));
        }
        return true;
    }
    void reduce() {
        vector<Rule> sorted(raw.begin(),raw.end());
        sort(sorted.begin(),sorted.end(),[](const Rule& x,const Rule& y){
            return x.size()==y.size()?x<y:x.size()<y.size();
        });
        for(auto &q:sorted) {
            bool skip=false;
            for(auto &r:rules) if(includes(q.begin(),q.end(),r.begin(),r.end())) {
                skip=true; break;
            }
            if(!skip) rules.push_back(q);
        }
    }
    // Every disjunction needs one candidate whose sites are forced equal.
    // Join only intersecting equality classes. Additional choices may
    // impose more equalities, but are unnecessary for the upper cover.
    bool place(const vector<Component>& parts, int limit) {
        if(++visits>limit) {limited=true;return true;}
        int best=100000;
        vector<Component> branch;
        for(const auto &q:rules) {
            bool done=false;
            for(int i:q) for(const auto &p:parts)
                if((cand[i].sites & ~p.sites).none()) done=true;
            if(done) continue;
            vector<Component> possible;
            for(int i:q) {
                Component m=cand[i];
                for(auto &p:parts) if(m.meets(p)) m.join(p);
                if(valid(m)) possible.push_back(move(m));
                if(int(possible.size())>=best) break;
            }
            if(possible.empty()) return false;
            if(int(possible.size())<best) {
                best=int(possible.size());
                branch=move(possible);
                if(best==1) break;
            }
        }
        if(branch.empty()) return true;
        for(const auto &m:branch) {
            vector<Component> child;
            for(auto &p:parts) if(!m.meets(p)) child.push_back(p);
            child.push_back(m);
            if(place(child,limit)) return true;
        }
        return false;
    }
    int check(int limit) {
        for(int u=1;u<=272;u++) if(gcd(u,N)<=3 && !add_pull(u)) return 0;
        reduce();
        return place({},limit)?(limited?3:2):1;
    }
};
#ifndef SPARSE_FOUR_LIBRARY
int main(int argc,char **argv) {
    int stride=argc>1?atoi(argv[1]):1, limit=argc>2?atoi(argv[2]):1000;
    char line[512];int num=0,counts[11][4]={};
    long long visits=0;
    while(fgets(line,sizeof(line),stdin)) {
        if(num++%stride) continue;
        Problem p;
        char *q=line;
        for(int i=0;i<4;i++) {
            int x=strtol(q,&q,10), l=fold(x);
            p.split[l]=true; p.base[l]=N-x;
        }
        while(*q==' ') {
            int z=strtol(q,&q,10);
            p.d.push_back(z); p.split[z]=true;
        }
        int r=p.check(limit);
        counts[p.d.size()][r]++;
        visits+=p.visits;
        if(r>=2) fputs(line,stdout);
    }
    for(int d=2;d<=10;d++) {
        auto &c=counts[d];
        if(c[0]+c[1]+c[2]+c[3])
            fprintf(stderr,"s=%d direct %d joint %d fits %d limits %d\n",d+4,c[0],c[1],c[2],c[3]);
    }
    fprintf(stderr,"joint visits %lld\n",visits);
}
#endif
