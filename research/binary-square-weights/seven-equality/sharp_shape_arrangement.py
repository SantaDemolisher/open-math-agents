"""Enumerate feasible rational collision spaces of n strictly increasing integer slopes.

All vector-space and feasibility operations are exact integer or rational arithmetic.
The equations defining a possible equality pattern are differences of pair sums.
Breadth-first intersection enumerates their distinct rational row spaces.
"""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import gcd,lcm
from functools import reduce


def primitive(vec, sign):
    den=reduce(lcm,(x.denominator for x in vec),1)
    row=tuple(int(x*den) for x in vec)
    factor=reduce(gcd,(abs(x) for x in row),0)
    if not factor:
        return row
    if sign and next(x for x in row if x)<0: factor=-factor
    return tuple(x//factor for x in row)


def reduce_row(row,basis):
    r=list(map(F,row))
    for b in basis:
        i=next(i for i,x in enumerate(b) if x)
        q=r[i]/b[i]
        r=[u-q*v for u,v in zip(r,b)]
    return tuple(r)


def add_row(basis,row):
    r=primitive(reduce_row(row,basis),True)
    if not any(r): return basis
    i=next(i for i,x in enumerate(r) if x)
    revised=[]
    for b in basis:
        q=F(b[i],r[i])
        revised.append(primitive([u-q*v for u,v in zip(b,r)],True))
    return tuple(sorted([*revised,r],key=lambda row:next(i for i,x in enumerate(row) if x)))


def possible(basis,dim):
    # Rows represent strict homogeneous inequalities dot(row, x)>0, with coordinates the nonzero slopes.
    # We require s1>0, s2-s1>0, s3-s2>0, s4-s3>0 after substituting the equalities.
    constraints={primitive(reduce_row(r,basis),False) for r in
                 [tuple(int(i==j)-int(i==j-1) for i in range(dim)) for j in range(dim)]}
    for col in range(dim):
        pos=[r for r in constraints if r[col]>0]
        neg=[r for r in constraints if r[col]<0]
        other={r for r in constraints if r[col]==0}
        for a in pos:
            for b in neg:
                other.add(primitive([u*(-b[col])+v*a[col] for u,v in zip(a,b)],False))
        constraints=other
    return not any(not any(r) for r in constraints)


def classify(n, maximum):
    # The first slope is zero; all other slopes are variables.
    dim=n-1
    slopes=[(0,)*dim]+[tuple(int(k==i) for k in range(dim)) for i in range(dim)]
    sums=[tuple(x+y for x,y in zip(a,b)) for a,b in combinations_with_replacement(slopes,2)]
    equations={primitive([x-y for x,y in zip(a,b)],True) for a,b in combinations(sums,2)}
    frontier={()}
    res=[]
    counts=[]
    while frontier:
        counts.append(len(frontier))
        new=set()
        for basis in frontier:
            different={reduce_row(v,basis) for v in sums}
            if len(different)<=maximum:
                assert len(basis)==dim-1
                reduced=[reduce_row(v,basis) for v in slopes]
                col=next(i for i in range(dim) if any(v[i] for v in reduced))
                ray=primitive([v[col] for v in reduced],True)
                res.append((len(different),ray))
            if len(basis)<dim-1:
                for eq in equations:
                    h=add_row(basis,eq)
                    if len(h)>len(basis) and possible(h,dim): new.add(h)
        frontier=new
    print('Feasible row spaces by rank:',counts)
    print('Distinct sums and normalized slopes:',sorted(res))
    return sorted(res)


if __name__=='__main__':
    assert classify(5,10)==[(9,(0,1,2,3,4)),(10,(0,1,2,3,5)),(10,(0,2,3,4,5))]
    assert classify(4,8)==[(7,(0,1,2,3)),(8,(0,1,2,4)),(8,(0,2,3,4))]
