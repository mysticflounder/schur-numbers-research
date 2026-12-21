"""Generate the [1,109] + [220,438] 5-color CNF, with optional symmetry."""
import argparse
from itertools import combinations
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('output',type=Path)
parser.add_argument('--sym',action='store_true')
args=parser.parse_args()
a=list(range(1,110))+list(range(220,439)); aset=set(a)
def v(n,c): return 5*a.index(n)+c+1
clauses=[]
for n in a:
    clauses.append([v(n,c) for c in range(5)])
    clauses.extend([[-v(n,c),-v(n,d)] for c,d in combinations(range(5),2)])
triples=[(x,y,x+y) for x in a for y in a if y>=x and x+y in aset]
clauses.extend([list(dict.fromkeys([-v(x,c),-v(y,c),-v(z,c)])) for x,y,z in triples for c in range(5)])
clauses.append([v(a[0],0)])
if args.sym:
    for i in range(109):
        for c in range(1,5):
            clauses.append([-v(a[i],c)]+[v(a[j],c-1) for j in range(i)])
with args.output.open('w') as f:
    f.write(f'p cnf {5*len(a)} {len(clauses)}\n')
    for clause in clauses: f.write(' '.join(map(str,clause))+' 0\n')
print('variables',5*len(a),'triples',len(triples),'clauses',len(clauses))
