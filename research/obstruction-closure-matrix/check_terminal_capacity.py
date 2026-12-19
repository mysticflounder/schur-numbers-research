# Independent scalar certificate replay, no numpy.
from itertools import product
from math import comb
from functools import lru_cache
def compositions(s,n):
 if n==1: yield (s,);return
 for a in range(s+1):
  for r in compositions(s-a,n-1):yield (a,)+r
def refinements(rows):
 for row in rows:
  for lows in product(*(range(c+1) for c in row)):
   yield tuple(v for c,l in zip(row,lows) for v in (l,c-l))
CERT={
 23:{4:[15,2,4,8,14,12],8:[255,8,32,64,128,254,252]},
 24:{4:[15,2,4,8,7,14,12],8:[255,2,4,8,16,32,64,128,127,254,63,126,252,62,241,242,248,60,226,240,56,224,192],
 16:[65535,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65534,16383,65523,65529,65532,16382,32764,65521,65528,16380,53244,65520,65504]}}
def get_tests(m,masks):
 B=[(1+545*i//m,545*(i+1)//m) for i in range(m)]+[(546,546)]
 tests=[]
 for mask in masks:
  D=[b for i,b in enumerate(B) if mask>>i&1]
  intersects=lambda l,h:l<=h and any(l<=v and u<=h for u,v in D)
  req=sum(v-u+1 for u,v in D)
  # count sum, difference, half and elements separately
  cross=[]; plus=[]; minus=[]; linear=[]
  for i,(a,b) in enumerate(B):
   for j,(c,d) in enumerate(B):
    if j<=i:continue
    f=int(intersects(a+c,b+d))+int(intersects(c-b,d-a))
    if f:cross.append((i,j,f))
   if intersects(2*a,2*b):plus.append(i)
   if intersects(1,b-a):minus.append(i)
   f=int(intersects((a+1)//2,b//2))+int(bool(mask>>i&1))
   if f:linear.append((i,f))
  tests.append((req,cross,plus,minus,linear))
 return tests
def keep(c,tests):
 c=c+(1,)
 for req,cross,plus,minus,linear in tests:
  n=sum(c[i]*c[j]*f for i,j,f in cross)+sum(c[i]*(c[i]+1)//2 for i in plus)+sum(c[i]*(c[i]-1)//2 for i in minus)+sum(c[i]*f for i,f in linear)
  if n<req:return False
 return True
for k,steps in CERT.items():
 rows=list(compositions(k-1,4))
 for m,masks in steps.items():
  tests=get_tests(m,masks)
  count=len(rows)
  rows=[r for r in rows if keep(r,tests)]
  print(k,m,count,len(rows),flush=True)
  if m!=max(steps):rows=list(refinements(rows))
 assert not rows
