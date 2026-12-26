// Prefix proof of interval deficits, with one cell interval for every rank.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=bitset<546>;
struct Cell{int a,b,n;};
struct State{Cell c[25];int len=0;void add(int a,int b,int n){
    if(!n)return;
    if(a>b||n>(b-a)/2+1||len>=25)throw logic_error("cell");
    c[len++]={a,b,n};
}};
struct Match{
    struct Job{int a,next;};
    int head[546],used=0;
    Job jobs[640];
    Match(){fill_n(head,546,-1);}
    void add(int a,int b,int n){
        if(a>545||b<1)return;
        b=min(b,545);
        while(n--){
            jobs[used]={max(1,a),head[b]};head[b]=used++;
        }
    }
    bool fails(int t,Mask* cut){
        using U=uint64_t;
        U avail[9];
        fill_n(avail,9,t?0xaaaaaaaaaaaaaaaaULL:0x5555555555555555ULL);
        avail[0]&=~U(1);avail[4]&=~(U(1)<<17);
        int need=272,remaining=used;
        int last[546],matched[546],n=0;
        for(int b=1;b<546;b++)for(int j=head[b];j>=0;j=jobs[j].next){
            if(!cut&&remaining<need)return true;
            --remaining;
            int a=jobs[j].a,w=a/64;
            U cand=avail[w]&(~U(0)<<(a%64));
            while(!cand&&w<b/64)cand=avail[++w];
            if(cand){
                int x=64*w+__builtin_ctzll(cand);
                if(x<=b){
                    avail[w]^=cand&-cand;
                    if(cut){last[n]=b;matched[n++]=x;}
                    if(--need==0)return false;
                }
            }
        }
        if(cut){
            for(int i=1;i<546;i++)if(avail[i/64]>>(i%64)&1)cut->set(i);
            for(int i=n;i-->0;){
                int x=matched[i];
                for(int y=x+2;y<=last[i];y+=2)if((*cut)[y]){cut->set(x);break;}
            }
            int count=0;
            for(int b=1;b<546;b++)for(int j=head[b];j>=0;j=jobs[j].next)
                for(int a=jobs[j].a;a<=b;a++)if((*cut)[a]){count++;break;}
            if(count>=int(cut->count()))throw logic_error("invalid Hall witness");
        }
        return true;
    }
};
int test(const State& s,Mask* cut=nullptr){
    for(int t=1;t>=0;t--){
        Match z;
        for(int i=0;i<s.len;i++){
            auto [a,b,n]=s.c[i];
            if(a%2==t){z.add(a,b,n);z.add(546-b,546-a,n);}
            if(a%2==0)z.add(a/2,b/2,n);
            if(!t){z.add(2*a,2*b,n*(n+1)/2);z.add(1,b-a,n*(n-1)/2);}
            for(int j=0;j<i;j++){
                auto [x,y,m]=s.c[j];
                if((x+a)%2!=t)continue;
                z.add(a+x,b+y,n*m);
                z.add(max(a-y,x-b),max(b-x,y-a),n*m);
            }
        }
        if(z.fails(t,cut))return 1+t;
    }
    return 0;
}
State child(const State& s,int id,int left){
    State r;
    for(int i=0;i<s.len;i++)if(i!=id)r.c[r.len++]=s.c[i];
    auto [a,b,n]=s.c[id];int m=((b-a)/2+1)/2;
    r.add(a,a+2*m-2,left);r.add(a+2*m,b,n-left);
    return r;
}
long long nodes,evals,leaves[3],pieces[50];
int maxdepth=0,look=0;
map<array<uint64_t,5>,int> ids;
void solve(const State& s,int depth){
    maxdepth=max(depth,maxdepth);nodes++;
    Mask cut;
    if(int v=test(s,&cut)){
        leaves[v]++;
        array<uint64_t,5> key{};
        int k=0,last=-9;
        for(int x=1;x<=545;x++)if(cut[x]){
            k+=x!=last+2;last=x;int j=x/2;
            key[j/64]|=uint64_t(1)<<(j%64);
        }
        key[4]|=uint64_t(v)<<62;
        auto [it,fresh]=ids.emplace(key,ids.size());
        if(fresh){
            cout<<"W "<<it->second<<" "<<v-1;
            for(int i=0;i<5;i++)cout<<" "<<(i==4?key[i]&0x1ffff:key[i]);
            cout<<"\n";
        }
        cout<<"L "<<it->second<<"\n";pieces[min(k,49)]++;
        return;
    }
    vector<pair<int,int>> order;
    for(int i=0;i<s.len;i++){
        auto [a,b,n]=s.c[i];int w=(b-a)/2+1;
        if(w>n)order.push_back({-(w-n)*n*(a%2?1:2),i});
    }
    if(order.empty())throw logic_error("unresolved singleton");
    sort(order.begin(),order.end());
    int id=order[0].second;
    double best=-1;
    for(int j=0;j<min(look,int(order.size()));j++){
        int index=order[j].second;
        auto [a,b,n]=s.c[index];int w=(b-a)/2+1;
        int lo=max(0,n-(w-w/2)),hi=min(n,w/2),good=0;
        for(int x=lo;x<=hi;x++){good+=bool(test(child(s,index,x)));evals++;}
        double quality=good==hi-lo+1?1e9:(-order[j].first)/double(hi-lo+1-good);
        if(quality>best){id=index;best=quality;}
        if(best==1e9)break;
    }
    auto [a,b,n]=s.c[id];int w=(b-a)/2+1;
    cout<<"S "<<id<<"\n";
    for(int x=max(0,n-(w-w/2));x<=min(n,w/2);x++)solve(child(s,id,x),depth+1);
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    look=stoi(argv[1]); int q=stoi(argv[2]), r=stoi(argv[3]), h=stoi(argv[4]);
    if(q<1||q>13||r<0||r>25-q||h<0||h>q)return 2;
    ios::sync_with_stdio(false);
    State s;
    s.add(1,271,r);s.add(2,272,25-q-r);s.add(275,545,h);s.add(274,544,q-h);
    solve(s,0);
    if(!cout.flush())return 3;
    cerr<<"nodes "<<nodes<<" cuts "<<ids.size()<<" even "<<leaves[1]<<" odd "<<leaves[2]<<" depth "<<maxdepth<<" extras "<<evals<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    for(int i=0;i<50;i++)if(pieces[i])cerr<<"runs "<<i<<" "<<pieces[i]<<"\n";
}
