from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from functools import lru_cache
from sympy import divisors
import json, pathlib
out=pathlib.Path(__file__).parent
shapes=[(0,1,2,3,5,6),(0,1,2,4,5,6),(0,1,2,3,4,7),(0,1,2,3,5,7),(0,2,3,4,5,7)]
@lru_cache(None)
def divs(n):return list(map(int,divisors(n)))
def oddparts(ws,slots,e):
 start=tuple(1 if w==1 else 0 for w in ws)
 for d,ps in slots.items():
  if d not in e and len(ps)==1 and any(ws[i]>1 for i in ps[0]):return
 doubles=[ps for d,ps in slots.items() if d not in e and len(ps)==2]
 def descend(a):
  pick=None
  for q0,q1 in doubles:
   for (i,j),(k,l) in [(q0,q1),(q1,q0)]:
    if a[i] and a[j]:
     x=a[i]*a[j]
     if a[k] and a[l]:
      if (x+a[k]*a[l]).bit_count()!=1:return
     elif pick is None or (a[k]>0 or a[l]>0):
      pick=(x,k,l)
  if pick is None:
   yield a;return
  x,k,l=pick
  for wy in range(1,ws[k]*ws[l]+1):
   y=(1<<(x.bit_count()+wy-1))-x
   if y<=0 or y.bit_count()!=wy:continue
   for k0 in ([a[k]] if a[k] else divs(y)):
    if y%k0 or k0.bit_count()!=ws[k]:continue
    l0=y//k0
    if l0.bit_count()!=ws[l] or (a[l] and l0!=a[l]) or (k==l and k0!=l0):continue
    a0=list(a);a0[k]=k0;a0[l]=l0;yield from descend(tuple(a0))
 yield from descend(start)
def Wparts():
 for marks in combinations(range(1,14),4):
  m=(0,)+marks+(14,)
  yield tuple(m[i+1]-m[i] for i in range(5))
def build():
 results=[]
 for span in range(4,7):
  for inner in combinations(range(1,span),3):
   S=(0,)+inner+(span,)
   if S>tuple(span-i for i in reversed(S)):continue
   slots={}
   for i,j in combinations_with_replacement(range(5),2):slots.setdefault(S[i]+S[j],[]).append((i,j))
   if len(slots)!=11:continue
   un=[];kn=[]
   for e in combinations_with_replacement(slots,3):
    for ws in Wparts():
     for a in oddparts(ws,slots,e):
      if any(len(slots[d])==1 and a[slots[d][0][0]] and a[slots[d][0][1]]
        and (a[slots[d][0][0]]*a[slots[d][0][1]]).bit_count()!=1+e.count(d) for d in set(e)):continue
      (kn if all(a) else un).append((e,ws,a))
   print(S,"unknown",len(un),"known",len(kn),flush=True)
   results.extend((S,e,ws,a) for e,ws,a in un+kn)
 (out/'five11_rows.json').write_text(json.dumps(results))
if __name__=='__main__':build()
