"""Independent standard-library check of the seven-term sharp lower bound 17."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from math import ceil, floor
from collections import Counter

N=7
ZERO=(F(0),)*8
UNIT=tuple(tuple(F(i==j) for j in range(8)) for i in range(8))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def instant(a):
    return all(not x for x in a[:-1])

@lru_cache(None)
def rewrite(form,images):
    return tuple(sum((a*images[i][j] for i,a in enumerate(form) if a),F(0)) for j in range(8))

@lru_cache(None)
def equate(images,rule):
    equation=rewrite(rule,images)
    pivot=next((i for i,x in enumerate(equation[:-1]) if x),None)
    if pivot is None:return None if equation[-1] else images
    scale=equation[pivot]
    return tuple(tuple(a-u[pivot]*v/scale for a,v in zip(u,equation)) if u[pivot] else u for u in images)

def make_slots(shape):
    out={}
    for i,j in combinations_with_replacement(range(7),2):
        f=tuple(a+b+int(k==7 and i!=j) for k,(a,b) in enumerate(zip(UNIT[i],UNIT[j])))
        out.setdefault(shape[i]+shape[j],[]).append((i,j,f))
    return out

def all_laws(shape,exceptions,slots):
    options=[]
    for degree,items in slots.items():
        if degree in exceptions or len(items)<2:continue
        raw=[f for i,j,f in items]
        choices=[]
        for mask in range(1,1<<len(raw)):
            ix=[i for i in range(len(raw)) if mask>>i&1]
            if len(ix)%2:continue
            first=raw[ix[0]]
            equal=tuple(sub(raw[i],first) for i in ix[1:])
            above=tuple(sub(sub(f,first),UNIT[7]) for i,f in enumerate(raw) if i not in ix)
            choices.append((equal,above))
        options.append(choices)
    options.sort(key=len)
    anchor=next(i for i in range(6) if shape[i]+1==shape[i+1])
    images=tuple(ZERO if i in (anchor,anchor+1) else u for i,u in enumerate(UNIT))
    def visit(k,images,ineq):
        if k<len(options):
            for equal,above in options[k]:
                updated=images
                for rule in equal:
                    updated=equate(updated,rule)
                    if updated is None:break
                if updated is not None:yield from visit(k+1,updated,ineq+above)
            return
        cuts=[rewrite(f,images) for f in ineq]
        if any(instant(f) and f[-1]<0 for f in cuts):return
        free=[i for i in range(7) if any(x[i] for x in images[:7])]
        if not free:
            if all(u[-1].denominator==1 for u in images[:7]):
                yield tuple((0,int(u[-1])) for u in images[:7]),0,0
            return
        assert len(free)==1
        p=free[0];lo=None;hi=None
        for expr in cuts:
            a,b=expr[p],expr[-1]
            if a>0:
                q=ceil(-b/a);lo=q if lo is None else max(q,lo)
            elif a<0:
                q=floor(-b/a);hi=q if hi is None else min(q,hi)
        if lo is not None and hi is not None and lo>hi:return
        assert all(u[p].denominator==u[-1].denominator==1 for u in images[:7])
        yield tuple((int(u[p]),int(u[-1])) for u in images[:7]),lo,hi
    return set(visit(0,images,()))

def residue_failure(shape,e,law,lo,hi):
    assert shape==tuple(range(7)) and len(e)==3 and all(1<d<11 for d in e)
    raw={}
    for i,j in combinations_with_replacement(range(7),2):
        a,b=law[i];c,d=law[j]
        raw.setdefault(i+j,[]).append((i,j,a+c,b+d+int(i!=j)))
    cutoff=0
    for slot in raw.values():
        slope=min(z[2] for z in slot)
        intercept=min(z[3] for z in slot if z[2]==slope)
        for _,_,k,b in slot:
            if k>slope:cutoff=max(cutoff,ceil(F(3+intercept-b,k-slope)))
    assert lo is not None
    for t in range(lo,(max(cutoff,lo) if hi is None else hi)+1):
        for A,B,C in product(range(1,8,2),repeat=3):
            odds=(1,1,A,B,C,1,1)
            for degree,slot in raw.items():
                low=min(a*t+b for _,_,a,b in slot)
                x=sum((odds[i]*odds[j])<<min(3,a*t+b-low) for i,j,a,b in slot)
                # Every positive extension of the residues has at least this many bits.
                least=(x&7).bit_count()+int(x>=8)
                if least>1+int(degree in e):break
            else:raise AssertionError((shape,e,law,t,odds))

def verify():
    counts=Counter();laws=set()
    for shape in combinations(range(10),7):
        if shape[0]!=0 or shape>tuple(shape[-1]-v for v in reversed(shape)):continue
        slots=make_slots(shape)
        for n in range(17-len(slots)):
            for e in combinations(sorted(slots),n):
                counts[len(slots)]+=1
                for law,lo,hi in all_laws(shape,e,slots):
                    residue_failure(shape,e,law,lo,hi)
                    laws.add((shape,e,law,lo,hi))
    assert len(laws)==7 and counts=={13:378,14:106,15:80,16:10}
    a=(1,1,2,2,4,2,4)
    square=[sum(a[i]*a[j] for i,j in product(range(7),repeat=2) if i+j==s) for s in range(13)]
    assert sum(x.bit_count() for x in square)==17
    print('Independent replay verified',sum(counts.values()),'cases and',len(laws),'surviving valuation families.')
    return laws
if __name__=='__main__':verify()
