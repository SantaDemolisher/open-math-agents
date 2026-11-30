"""Exact certificate for the sharp minimum 17 at seven positive coefficients."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from sympy import Matrix, Poly, symbols, linsolve, ceiling, floor
import json

V=symbols('v:7')
@lru_cache(None)
def row(expr):
    p=Poly(expr,*V)
    return tuple(p.coeff_monomial(x) for x in V)+(p.TC(),)
@lru_cache(None)
def reduce(rows):
    m,piv=Matrix(rows).rref()
    if 7 in piv:return None
    return tuple(tuple(r) for r in m.tolist() if any(r))

def slots(shape):
    terms={}
    for i,j in combinations_with_replacement(range(7),2):
        terms.setdefault(shape[i]+shape[j],[]).append((i,j))
    return terms

def valuation_laws(shape,excluded):
    terms=slots(shape);constraints=[]
    for degree,pairs in terms.items():
        if degree in excluded or len(pairs)==1:continue
        raw=[V[i]+V[j]+int(i!=j) for i,j in pairs]
        choices=[]
        for count in range(2,len(raw)+1,2):
            for ix in combinations(range(len(raw)),count):
                lowest=raw[ix[0]]
                eq=tuple(row(raw[j]-lowest) for j in ix[1:])
                ge=tuple(x-lowest-1 for j,x in enumerate(raw) if j not in ix)
                choices.append((eq,ge))
        constraints.append(choices)
    constraints.sort(key=len)
    j=next(j for j in range(6) if shape[j+1]==shape[j]+1)
    initial=reduce((row(V[j]),row(V[j+1])))
    def visit(index,state,ineq):
        if index<len(constraints):
            for eq,ge in constraints[index]:
                m=reduce(state+eq)
                if m is not None:yield from visit(index+1,m,ineq+ge)
            return
        sol=next(iter(linsolve([sum(a*x for a,x in zip(r,V))+r[-1] for r in state],V)))
        subs=dict(zip(V,sol))
        conditions=[x.subs(subs).expand() for x in ineq]
        if any(c.is_number and c<0 for c in conditions):return
        free=set().union(*(s.free_symbols for s in sol))
        if not free:
            if all(s.is_integer for s in sol):yield tuple((0,int(s)) for s in sol),0,0
            return
        assert len(free)==1, (shape,excluded,sol)
        x=next(iter(free));lo=None;hi=None
        for c in conditions:
            a,b=c.coeff(x),c.subs(x,0)
            if a>0:
                q=int(ceiling(-b/a))
                lo=q if lo is None else max(lo,q)
            if a<0:
                q=int(floor(-b/a))
                hi=q if hi is None else min(hi,q)
        if lo is not None and hi is not None and lo>hi:return
        assert all(s.coeff(x).is_integer and s.subs(x,0).is_integer for s in sol)
        yield tuple((int(s.coeff(x)),int(s.subs(x,0))) for s in sol),lo,hi
    return set(visit(0,initial,()))

def residues(shape,excluded,law,lo,hi):
    assert shape==tuple(range(7)) and len(excluded)==3 and set(excluded)<=set(range(2,11))
    # The four outer singleton slots force normalized parts 0,1,5,6 to one.
    terms=slots(shape);groups=[];threshold=0
    for degree,pairs in terms.items():
        raw=[(law[i][0]+law[j][0],law[i][1]+law[j][1]+int(i!=j),i,j) for i,j in pairs]
        slope=min(a for a,_,_,_ in raw)
        bias=min(b for a,b,_,_ in raw if a==slope)
        threshold=max(threshold,*(3+abs(b-bias) for a,b,_,_ in raw if a>slope),0)
        groups.append((degree,raw))
    assert lo is not None
    last=hi if hi is not None else max(lo,threshold)
    for t in range(lo,last+1):
        shifts=[]
        for d,raw in groups:
            small=min(a*t+b for a,b,_,_ in raw)
            shifts.append((1+int(d in excluded),[(i,j,min(3,a*t+b-small)) for a,b,i,j in raw]))
        for u,v,z in product((1,3,5,7),repeat=3):
            coeff=(1,1,u,v,z,1,1)
            for weight,group in shifts:
                least=sum((coeff[i]*coeff[j])<<power for i,j,power in group)
                low=least%8
                if low.bit_count()>weight or (low.bit_count()==weight and least>low):break
            else:raise AssertionError((shape,excluded,law,t,u,v,z))
    return last-lo+1

def verify():
    trials=Counter();live=[];tests=0
    for width in range(6,10):
        for inner in combinations(range(1,width),5):
            shape=(0,)+inner+(width,)
            if shape>tuple(width-i for i in reversed(shape)):continue
            degrees=sorted(slots(shape))
            if len(degrees)>16:continue
            for nbad in range(17-len(degrees)):
                for excluded in combinations(degrees,nbad):
                    trials[len(degrees)]+=1
                    for law,lo,hi in valuation_laws(shape,excluded):
                        live.append((shape,excluded,law,lo,hi))
                        tests+=residues(shape,excluded,law,lo,hi)
    assert len(live)==7
    example=(1,1,2,2,4,2,4)
    squared=[sum(example[i]*example[j] for i in range(7) for j in range(7) if i+j==d) for d in range(13)]
    assert sum(x.bit_count() for x in squared)==17
    print('Exception patterns by sumset size',dict(sorted(trials.items())))
    print('Surviving valuation families',len(live),'modulo-8 specializations',tests,'odd triples per test',64)
    print('Attaining example',example,'square',squared)
    return live
if __name__=='__main__':verify()
