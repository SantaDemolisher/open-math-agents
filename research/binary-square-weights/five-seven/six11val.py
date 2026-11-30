from itertools import combinations_with_replacement,combinations,product
from collections import Counter
from math import lcm
from pathlib import Path
import sympy as s
d=Path(__file__).parent
S=range(6);slots={};v=s.symbols('v:6');C=Counter()
for i,j in combinations_with_replacement(S,2):slots.setdefault(i+j,[]).append((i,j))
for line in (d/'six11-survive.txt').read_text().splitlines():
 row=list(map(int,line.split())); e,a=row[:3],row[3:]
 laws=[]
 for deg,P in slots.items():
  if deg in e or len(P)==1: continue
  odd=[a[i]*a[j] for i,j in P];ex=[v[i]+v[j]+int(i!=j) for i,j in P]
  if len(P)==2:laws.append([[ex[0]-ex[1]]]);continue
  opts=[]
  for i,j in combinations(range(3),2):
   k=3-i-j;ss=odd[i]+odd[j];r=(ss&-ss).bit_length()-1
   if ((ss>>r)+odd[k]).bit_count()==1:opts.append([ex[i]-ex[j],ex[i]+r-ex[k]])
  laws.append(opts)
 for eq in product(*laws):
  sol=s.linsolve([v[0],v[1]]+[f for L in eq for f in L],v)
  if sol==s.EmptySet:C['inconsistent']+=1;continue
  val=next(iter(sol));syms=set().union(*(f.free_symbols for f in val))
  if len(syms)>1:
   C['pending']+=1;print('PENDING',e,a,val);continue
  X=syms.pop() if syms else s.Symbol('X')
  m=lcm(*(int(c.q) for f in val for c in (f.coeff(X),f.subs(X,0))))
  for r in range(m):
   constants=[f.subs(X,r) for f in val]
   if any(t.q!=1 for t in constants):continue
   constants=list(map(int,constants));h=[int(m*f.coeff(X)) for f in val]
   grps=[]
   for P in slots.values():
    off=min(constants[i]+constants[j] for i,j in P);g={}
    for i,j in P:
     c=a[i]*a[j]*(1+(i!=j))<<(constants[i]+constants[j]-off);q=h[i]+h[j];g[q]=c+g.get(q,0)
    grps.append(g)
   R=1+max(c.bit_length() for G in grps for c in G.values()) if any(h) else 0
   for x in range(-R,R+1):
    def wt(G):
     lo=min(q*x for q in G)
     return sum(c<<(q*x-lo) for q,c in G.items()).bit_count()
    assert sum(wt(G) for G in grps)!=14,(a,constants,h,x)
    C['checked']+=1
print(C)
assert C == {'inconsistent':322,'checked':10}, C
