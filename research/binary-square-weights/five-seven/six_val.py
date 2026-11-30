from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
from math import lcm
import sympy as sym
import json
base=Path(__file__).parent
def check(S,rows):
 v=sym.symbols('v:'+str(len(S)));slots={}
 for i,j in combinations_with_replacement(range(len(S)),2):slots.setdefault(S[i]+S[j],[]).append((i,j))
 def exp(ij):
  i,j=ij;return v[i]+v[j]+int(i!=j)
 counts=Counter()
 for e,ws,a in rows:
  eq=[v[0],v[1]]+[exp(P[0])-exp(P[1]) for d,P in slots.items() if d not in e and len(P)==2]
  solutions=sym.linsolve(eq,v)
  if solutions==sym.EmptySet:counts['inconsistent']+=1;continue
  val=next(iter(solutions))
  syms=set().union(*(f.free_symbols for f in val))
  assert len(syms)<=1
  X=syms.pop() if syms else sym.Symbol('X')
  m=lcm(*(int(c.q) for f in val for c in (f.coeff(X),f.subs(X,0))))
  for r in range(m):
   constants=[f.subs(X,r) for f in val]
   if any(t.q!=1 for t in constants):continue
   constants=list(map(int,constants));slopes=[int(m*f.coeff(X)) for f in val]
   grps=[]
   for P in slots.values():
    off=min(constants[i]+constants[j] for i,j in P);g={}
    for i,j in P:
     coeff=(a[i]*a[j]*(1+(i!=j)))<<(constants[i]+constants[j]-off)
     h=slopes[i]+slopes[j];g[h]=coeff+g.get(h,0)
    grps.append(g)
   R=(1+max(c.bit_length() for G in grps for c in G.values())) if any(slopes) else 0
   counts['integer_laws']+=1
   for x in range(-R,R+1):
    def weight(G):
     q=min(h*x for h in G);return sum(c<<(h*x-q) for h,c in G.items()).bit_count()
    assert sum(weight(g) for g in grps)!=14,(e,a,constants,slopes,x)
    counts['specializations']+=1
 return dict(counts)
if __name__=='__main__':print(check((0,1,2,3,4,6),json.loads((base/'six12_known.json').read_text())))
