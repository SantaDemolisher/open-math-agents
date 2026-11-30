"""Exclude all non-power-of-two central coefficients in an AP equality case.

Every feasible valuation gives a slot profile of distances above its minimum,
capped at six. Reduction modulo 64 then suffices for an exhaustive odd-part test.
"""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor, lcm
from equality_four import residual, make_slots
from seven_standard import rewrite, sub, equate

S=tuple(range(7));p=make_slots(S);active=sorted(i for i in p if len(p[i])>1)
H=6
def profile(v):
    row=[]
    for d in active:
        e=[v[i]+v[j]+(i!=j) for i,j,_ in p[d]]
        row.extend(min(H,t-min(e)) for t in e)
    return tuple(row)
def reps(law,lo,hi,step,r):
    # integer y multiplies period, i.e. x=r+step*y. Every capped difference
    # stays constant away from crossings of the levels -H,...,H.
    law=[(a*step,b+a*r) for a,b in law]
    assert all(a.denominator==1 and b.denominator==1 for a,b in law)
    grid=set()
    if lo is not None:grid.add(ceil((lo-r)/F(step)))
    if hi is not None:grid.add(floor((hi-r)/F(step)))
    for d in active:
        e=[(law[i][0]+law[j][0],law[i][1]+law[j][1]+(i!=j)) for i,j,_ in p[d]]
        for (a,b),(c,f) in combinations(e,2):
            if a!=c:
                for k in range(-H,H+1):
                    cut=floor((k-b+f)/(a-c))
                    grid.update((cut-1,cut,cut+1,cut+2))
    if not grid:grid.add(0)
    return [tuple(int(a*y+b) for a,b in law) for y in grid if (lo is None or r+step*y>=lo) and (hi is None or r+step*y<=hi)]
def one(images,cuts):
    free=[i for i in range(7) if any(r[i] for r in images[:7])]
    if not free:
        if all(r[-1].denominator==1 for r in images[:7]) and all(rewrite(r,images)[-1]>=0 for r in cuts):
            yield profile([int(r[-1]) for r in images[:7]])
        return
    i,=free;law=tuple((r[i],r[-1]) for r in images[:7]);lo=hi=None
    for f in cuts:
        r=rewrite(f,images);a,b=r[i],r[-1]
        if a>0:lo=ceil(-b/a) if lo is None else max(lo,ceil(-b/a))
        elif a<0:hi=floor(-b/a) if hi is None else min(hi,floor(-b/a))
        elif b<0:return
    if lo is not None and hi is not None and lo>hi:return
    step=lcm(*(z.denominator for ab in law for z in ab))
    for c in range(step):
        if all((a*c+b).denominator==1 for a,b in law):
            for v in reps(law,lo,hi,step,c):yield profile(v)
def feasible(cuts):
    low=[];high=[];other=[]
    for a,b,c in cuts:
        if a>0:low.append((b/a,c/a))
        elif a<0:high.append((b/-a,c/-a))
        else:other.append((b,c))
    for a,b in low:
        for c,d in high:other.append((a+c,b+d))
    lo=hi=None
    for a,b in other:
        if a>0:lo=-b/a if lo is None else max(lo,-b/a)
        elif a<0:hi=-b/a if hi is None else min(hi,-b/a)
        elif b<0:return False
    return lo is None or hi is None or lo<=hi
def two(free,images,cuts):
    aa,bb=free
    forms={d:[rewrite(t,images) for _,_,t in p[d]] for d in active}
    diffs={sub(f,g) for row in forms.values() for f,g in combinations(row,2) if (f[aa],f[bb])!=(g[aa],g[bb])}
    seen=set()
    for r in diffs:
        for k in range(-H,H+1):
            eq=(*r[:-1],r[-1]-k);new=equate(images,eq)
            if new is not None and new not in seen:
                seen.add(new);yield from one(new,cuts)
    project=lambda f:(f[aa],f[bb],f[-1])
    initial=[project(c) for c in cuts]
    def far(i,current,above):
        if not feasible(above):return
        if i==len(active):yield tuple(current);return
        row=[project(f) for f in forms[active[i]]]
        for slope in set(f[:2] for f in row):
            m=min(f[2] for f in row if f[:2]==slope)
            deltas=[];more=[]
            for a,b,c in row:
                if (a,b)==slope:
                    w=c-m
                    if w.denominator!=1:break
                    deltas.append(min(H,int(w)))
                else:
                    deltas.append(H);more.append((a-slope[0],b-slope[1],c-m-H-1))
            else:yield from far(i+1,current+deltas,above+more)
    yield from far(0,[],initial)

def excludes_odd_parts(E,cap):
    rows=[];start=0
    for d in active:
        terms=p[d];part=cap[start:start+len(terms)];start+=len(terms)
        rows.append([(1<<shift,i,j) for shift,(i,j,_) in zip(part,terms)])
    assert start==len(cap)
    def ok(d,a):
        n=sum(c*a[i]*a[j] for c,i,j in rows[d-2])
        return (n%64).bit_count()+(n>=64) <= 1+(d in E)
    # 65 is the first allowed high odd number congruent to one modulo 64.
    # A minimum representative supplies a lower bound while preserving all low bits.
    odds=range(1,66,2)
    U=[u for u in odds if ok(2,(1,1,u,1,1,1,1))]
    Z=[z for z in odds if ok(10,(1,1,1,1,z,1,1))]
    for u in U:
        for v in odds:
            if not ok(3,(1,1,u,v,1,1,1)):continue
            for z in Z:
                if u==v==z==1:continue
                a=(1,1,u,v,z,1,1)
                if all(ok(d,a) for d in (9,4,5,6,7,8)):return False
    return True

def verify():
    single=set();double=set();counts={}
    for E in combinations(active,4):
        for law in residual(S,E,details=True):
            kind=law[0];counts[kind]=counts.get(kind,0)+1
            if kind=='multi':
                assert len(law[1])==2
                double.update((E,c) for c in two(*law[1:]))
            else:
                vs=reps(*law[1:]) if kind=='one' else [law[1]]
                single.update((E,profile(v)) for v in vs)
    assert counts=={'fixed':44,'one':46,'multi':10}
    assert len(single)==330 and len(double)==126
    for E,c in single|double:assert excludes_odd_parts(E,c),(E,c)
    print('Verified 44 fixed, 46 one-parameter and 10 two-parameter branches; 330 + 126 capped profiles exclude every nontrivial odd part.')
if __name__=='__main__':verify()
