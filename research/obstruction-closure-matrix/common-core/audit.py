"""Audit generated common-core DIMACS using sum targets and clause multisets."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
A=list(range(1,110))+list(range(220,439)); present=set(A); index={n:i for i,n in enumerate(A)}
def v(n,c): return 5*index[n]+c+1
expected=Counter()
def clause(xs): expected[tuple(sorted(set(xs)))]+=1
for n in A:
    clause(v(n,c) for c in range(5))
    for c,d in combinations(range(5),2): clause((-v(n,c),-v(n,d)))
counts=Counter()
for z in A:
    for x in A:
        y=z-x
        if y in present and x<=y:
            counts['total']+=1
            counts['low' if z<=109 else 'mixed']+=1
            if x==y: counts['diagonal']+=1
            for c in range(5): clause((-v(x,c),-v(y,c),-v(z,c)))
clause((v(1,0),))
assert counts=={'total':20846,'low':2970,'mixed':17876,'diagonal':54},counts

def check(path,sym):
    want=expected.copy()
    if sym:
        for n in range(1,110):
            for c in range(1,5):
                lits=[-v(n,c)]+[v(m,c-1) for m in range(1,n)]
                want[tuple(sorted(set(lits)))]+=1
    got=Counter(); header=None
    for line in path.read_text().splitlines():
        if line.startswith('c') or not line: continue
        if line.startswith('p '):
            header=line.split(); continue
        vals=list(map(int,line.split())); assert vals[-1]==0 and 0 not in vals[:-1]
        got[tuple(sorted(set(vals[:-1])))]+=1
    assert header==['p','cnf','1640',str(sum(want.values()))],header
    assert got==want,('unexpected',sum((got-want).values()),'missing',sum((want-got).values()))
    print(path.name,'PASS',sum(got.values()),'clauses',dict(counts))
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('cnf',type=Path)
parser.add_argument('--sym',action='store_true')
args=parser.parse_args()
check(args.cnf,args.sym)
