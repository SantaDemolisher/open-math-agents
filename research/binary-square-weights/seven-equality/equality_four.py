"""Prove the complete list of seven-term equality supports for square weight 17."""
from itertools import combinations, combinations_with_replacement
from math import ceil, floor, lcm
from seven_standard import ZERO, UNIT, make_slots, sub, equate, instant, rewrite
from equality_dag import walk

def shapes():
    seen=set(); rays=set()
    def visit(b):
        if b in seen:return
        seen.add(b);out=walk(b)
        if out[0]=='ray':
            r=out[1];assert r[0]==0 and all(x<y for x,y in zip(r,r[1:]))
            assert any(y-x==1 for x,y in zip(r,r[1:]))
            assert len({x+y for x in r for y in r})<=17
            rays.add(min(r,tuple(r[-1]-x for x in reversed(r))))
        else:
            for child in set(out[2].values()):visit(child)
    visit(())
    check={r for r in combinations(range(11),7) if r[0]==0 and r<=tuple(r[-1]-x for x in reversed(r)) and len({x+y for x in r for y in r})<=17}
    assert rays==check and len(rays)==44
    return sorted(rays),len(seen)

def residual(S,E,details=False):
    slots=make_slots(S);groups=[]
    for d,terms in slots.items():
        if d in E or len(terms)<2:continue
        row=[f for _,_,f in terms];choices=[]
        for k in range(2,len(row)+1,2):
            for inds in combinations(range(len(row)),k):
                pivot=row[inds[0]]
                equal=[sub(row[i],pivot) for i in inds[1:]]
                above=[sub(sub(f,pivot),UNIT[7]) for i,f in enumerate(row) if i not in inds]
                choices.append((equal,above))
        groups.append(choices)
    groups.sort(key=len)
    a=next(i for i in range(6) if S[i+1]==S[i]+1)
    initial=tuple(ZERO if i in (a,a+1) else z for i,z in enumerate(UNIT))
    def descend(k,images,cuts):
        if k<len(groups):
            for eq,ineq in groups[k]:
                new=images
                for r in eq:
                    new=equate(new,r)
                    if new is None:break
                if new is not None:yield from descend(k+1,new,cuts+ineq)
            return
        bounds=list(map(lambda r:rewrite(r,images),cuts))
        if any(instant(r) and r[-1]<0 for r in bounds):return
        free=[i for i in range(7) if any(r[i] for r in images[:7])]
        if not free:
            if all(r[-1].denominator==1 for r in images[:7]):yield ('fixed',tuple(int(r[-1]) for r in images[:7]))
            return
        if len(free)>1:
            yield (('multi',tuple(free),images,tuple(bounds)) if details else ('undecided',tuple(free)));return
        i=free[0];lo=hi=None
        for r in bounds:
            a,b=r[i],r[-1]
            if a>0:lo=ceil(-b/a) if lo is None else max(lo,ceil(-b/a))
            if a<0:hi=floor(-b/a) if hi is None else min(hi,floor(-b/a))
        if lo is not None and hi is not None and lo>hi:return
        law=tuple((r[i],r[-1]) for r in images[:7])
        period=lcm(*(v.denominator for ab in law for v in ab))
        for c in range(period):
            if all((a*c+b).denominator==1 for a,b in law):
                if lo is not None and hi is not None and lo+(c-lo)%period>hi:continue
                yield ('one',law,lo,hi,period,c)
    return set(descend(0,initial,[]))

EXAMPLES={
  (0,1,2,3,4,5,6):(1,1,2,2,4,2,4),
  (0,1,2,3,4,5,7):(1,2,2,1,2,2,2),
  (0,1,2,3,4,6,8):(1,2,2,2,2,2,2),
  (0,1,2,3,5,6,8):(1,2,2,4,8,8,16)}
def square_weight(S,A):
    rows={}
    for i,j in combinations_with_replacement(range(7),2):
        d=S[i]+S[j];rows[d]=rows.get(d,0)+(1 if i==j else 2)*A[i]*A[j]
    return sum(n.bit_count() for n in rows.values())
def verify():
    shapes_list,nodes=shapes();rem={}
    for S in shapes_list:
        if S in EXAMPLES:
            assert square_weight(S,EXAMPLES[S])==17
            continue
        slots=make_slots(S);multi=[d for d,x in slots.items() if len(x)>1]
        for E in combinations(sorted(multi),17-len(slots)):
            laws=residual(S,E)
            if laws:rem[S,E]=laws
    A=(0,1,2,3,4,5,8);B=(0,1,2,3,4,6,7)
    assert set(rem)=={(A,(6,8)),(B,(2,5))}
    assert rem[A,(6,8)]=={('fixed',(0,0,-1,-1,-3,-3,-6))}
    from fractions import Fraction as F
    half=(F(1,2),F(1,2));zero=(0,0);one=(1,0)
    assert rem[B,(2,5)]=={('one',(zero,zero,half,half,half,one,one),3,None,2,1)}
    # Each case has just one admissible two-element superset of its exceptional
    # multiple slots. A strict subset would have more than one such superset.
    for S,E in [(A,(6,8)),(B,(2,5))]:
        slots=make_slots(S);mixed=[d for d,ts in slots.items() if len(ts)>1]
        assert len(slots)==15 and len(mixed)>len(E)==2
        for k in range(len(E)):
            for small in combinations(E,k):
                assert sum(set(small)<=set(test) for test in combinations(mixed,len(E)))>1
    # A: singleton dyadic products force odd parts of all but position 2 to one.
    forced=lambda S,E:{i for d,ts in make_slots(S).items() if d not in E and len(ts)==1 for i in ts[0][:2]}
    assert forced(A,(6,8))=={0,1,3,4,5,6}
    v=(0,0,-1,-1,-3,-3,-6)
    ts=make_slots(A)[8];vs=[v[i]+v[j]+int(i!=j) for i,j,_ in ts]
    assert all(i in forced(A,(6,8)) and j in forced(A,(6,8)) for i,j,_ in ts)
    assert sum(2**(e-min(vs)) for e in vs)==11 and (11).bit_count()==3
    # B: write v2=v3=v4=a≥2 and v5=v6=2a−1. Remaining odd parts U,V.
    # E2 = 1 + 2^(a+1)U forces w(U)=1 and U=1.
    # E5 = 2^(a+1)(1 + 2^a U V) forces V=1.
    # Pure degree eight then has two bits at 2a+1 and 3a, distinct for a≥2.
    assert forced(B,(2,5))=={0,1,4,5,6}
    assert {d:[(i,j) for i,j,_ in make_slots(B)[d]] for d in (2,5,8)}=={2:[(0,2),(1,1)],5:[(1,4),(2,3)],8:[(1,6),(2,5),(4,4)]}
    print('Verified',nodes,'collision states, 44 support shapes, 2 impossible residual cases, and 4 different attaining shapes.')
if __name__=='__main__':verify()
