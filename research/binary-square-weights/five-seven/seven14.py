"""Exact one-parameter certificate for the seven-point AP at binary weight 14."""
from itertools import product
from collections import Counter
import json
def w(x): return x.bit_count()
def complement(x,wy): return (1<<(w(x)+wy-1))-x
patterns=set()
for u in range(1,9):
 for v in range(1,9):
  z=10-u-v
  if z<1:continue
  # Every assignment has all except at most one of the four side constraints.
  # Reflection permits selecting the possible exceptional slot from 2,3.
  Z=(1<<z)-1
  V=complement(Z,v)
  for U in [complement(V,u) if V>0 else 0,(1<<u)-1]:
   if min(U,V)>0 and [w(U),w(V),w(Z)]==[u,v,z]:
    patterns.add((1,1,U,V,Z,1,1))
    patterns.add((1,1,Z,V,U,1,1))
for h in range(1,5):
 B=1+(1<<h)
 for u in range(1,8):
  for v in range(1,8):
   z=9-u-v
   if z<1:continue
   U=complement(B*B,u)
   Z=(1<<z)-1
   V=complement(Z,v)
   if min(U,V)>0 and [w(U),w(V),w(Z)]==[u,v,z]:
    patterns.add((1,B,U,V,Z,1,1))
    patterns.add((1,1,Z,V,U,B,1))
def mix(X,Y,d):
 # weight of 2^d X + Y; may clear a dyadic denominator
 return w((X<<max(d,0))+(Y<<max(-d,0)))
def checks():
 counts=Counter(); slopes=[0,0,0,0,1,2,3]
 max_x=0
 for a in sorted(patterns):
  C=a[0]**2,a[0]*a[1],a[5]*a[6],a[6]**2
  side=[(a[0]*a[2],a[1]**2),(a[0]*a[3],a[1]*a[2]),
        (a[3]*a[6],a[4]*a[5]),(a[4]*a[6],a[5]**2)]
  s0=sum(map(w,C))
  allowable=[]
  for idx,(X,Y) in enumerate(side):
   # If sum of input weights > allowed value, all |d| past widths fail;
   # if allowance=1 then equality requires d=0.
   allowance=9-s0-sum(1 if w(F+G)==1 else 2 for k,(F,G) in enumerate(side) if k!=idx)
   if w(X)+w(Y)<=allowance:
    assert X==Y==1 and a.count(255)==1 and a.count(1)==6
    # A nonzero shift spends the sole surplus, forcing the 255² slot to be a power.
    allowance=1;counts["single255_unbounded_side_excluded"]+=1
   assert w(X)+w(Y)>allowance
   R=max(X,Y).bit_length()+1
   allowable.append([(d,mix(X,Y,d)) for d in range(-R,R+1) if mix(X,Y,d)<=allowance])
  for cfg in product(*allowable):
   ds,ws=zip(*cfg)
   if s0+sum(ws)>9:continue
   d2,d3,d9,d10=ds
   t2=d2-1;t3=t2+d3
   parity=(d9+d10-1-t3)%2
   t5=parity;t6=(3*t5+d9+d10-1-t3)//2;t4=2*t5-t6+d10-1
   intercept=[0,0,t2,t3,t4,t5,t6]
   groups=[]
   for i in range(4,9):
    contributions={}
    pairs=[(j,i-j) for j in range(7) if j<=i-j<=6]
    emin=min(intercept[j]+intercept[l] for j,l in pairs)
    for j,l in pairs:
     power=slopes[j]+slopes[l]
     c=a[j]*a[l]*(1+(j!=l)) << (intercept[j]+intercept[l]-emin)
     contributions[power]=contributions.get(power,0)+c
    groups.append(contributions)
   R=max(c.bit_length() for G in groups for c in G.values())+1
   max_x=max(R,max_x)
   for x in range(-R,R+1):
    sumw=0
    for G in groups:
     offset=min(m*x for m in G)
     sumw+=w(sum(c<<(m*x-offset) for m,c in G.items()))
    assert s0+sum(ws)+sumw!=14,(a,ds,x)
    counts['checked']+=1
   counts['laws']+=1
 return {'patterns':len(patterns),'maximum_slope_cutoff':max_x,**counts}
if __name__=='__main__':print(json.dumps(checks()))
if __name__=='__main__':
 result=checks()
 assert (result['laws'],result['checked'],result['maximum_slope_cutoff'])==(116,3526,24), result
