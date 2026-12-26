// Check three explicit mark sets. Use the same joint-pullback routine
// as the main census, with one more necessary disjunction per row.
#define SPARSE_FOUR_LIBRARY
#include "../joint.cpp"
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
int main() {
    string line;
    set<string> seen;
    while(getline(cin,line)) {
        int period;
        vector<int> residues;
        if(line=="52 130 234 299 78 117 182 260") {
            period=14; residues={0,1,2,3,8,9,10,11};
        } else if(line=="78 104 247 260 26 39 52 182") {
            period=7; residues={0,2,4,6};
        } else if(line=="104 234 260 416 26 52 182 208") {
            period=7; residues={0,1,5,6};
        } else continue;
        seen.insert(line);
        Problem p;
        int g=N;
        istringstream in(line);
        for(int j=0;j<8;j++) {
            int x;
            if(!(in>>x)) return 1;
            g=gcd(g,x);
            p.split[fold(x)]=true;
            if(j<4) p.base[fold(x)]=N-x;
            else p.d.push_back(x);
        }
        for(int u=1;u<=272;u++) if(gcd(u,N)<=3 && !p.add_pull(u)) return 1;
        vector<int> marks;
        for(int i=0;i<N/g;i++)
            if(find(residues.begin(),residues.end(),i%period)!=residues.end()) marks.push_back(i);
        if(g*marks.size()<307) return 1;
        auto pick=[&](int gap){
            int x=g*gap;
            // Read the ordinary positive gap unless it has the terminal colour.
            return p.base[fold(x)]?p.base[fold(x)]:x;
        };
        Rule row;
        for(int a:marks) for(int b:marks) if(a<b) for(int c:marks) if(b<c) {
            int h=p.index(pick(b-a),pick(c-b),pick(c-a));
            if(h>=0) row.push_back(h);
        }
        sort(row.begin(),row.end());
        row.erase(unique(row.begin(),row.end()),row.end());
        p.raw.insert(row);
        p.reduce();
        if(p.place({},10000)) return 1;
        cout<<line<<" | "<<g<<" copies of "<<marks.size()<<" marks, "
            <<row.size()<<" source sets, "<<p.visits<<" visits, excluded\n";
    }
    return seen.size()==3?0:1;
}
