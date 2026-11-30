"""Independently reconstruct order cones from six active equations.

This verifier replaces pairwise ray clipping and the first antichain
recursion. It shares the documented rational interval primitives and
reproves every integer price inequality in the supplied certificate.
"""
from functools import lru_cache,reduce
from itertools import combinations
from math import gcd
from pathlib import Path
import json,sys
from rank_two_certificate import U,fisher_loss
N=7;B=1<<28
FORMS=(( -1,0,1,0,0,0,0),(-1,0,0,0,0,0,1),(-1,0,0,0,1,0,0))
# Compute in gap coordinates from the stated comparisons independently.
CMP=[(2,0,1),(6,0,5),(4,0,3)]
H=tuple(tuple(int(i<=a)-int(i<=b)-int(i<=c) for i in range(N)) for a,b,c in CMP)
I=tuple(tuple(int(i==j) for i in range(N)) for j in range(N))
assert H==FORMS

def det(a):
    a=[list(r) for r in a];n=len(a);sgn=div=1
    for k in range(n-1):
        if a[k][k]==0:
            j=next((j for j in range(k+1,n) if a[j][k]),None)
            if j is None:return 0
            a[k],a[j]=a[j],a[k];sgn=-sgn
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=a[i][j]*pivot-a[i][k]*a[k][j]
                assert z%div==0
                a[i][j]=z//div
        div=pivot
    return sgn*a[-1][-1]
def dot(x,y): return sum(a*b for a,b in zip(x,y))

@lru_cache(maxsize=None)
def rays_for(path):
    forms=I+H[:len(path)]
    rays=set()
    for rows in combinations(forms,6):
        # A simple extreme ray in a pointed cone of R^7 is orthogonal
        # to six linearly independent active inequalities/equalities.
        normal=tuple((-1)**j*det(tuple(r[:j]+r[j+1:] for r in rows)) for j in range(N))
        if not any(normal):continue
        if max(normal)<=0:normal=tuple(-v for v in normal)
        if min(normal)<0:continue
        g=reduce(gcd,normal);normal=tuple(v//g for v in normal)
        val=[dot(normal,h) for h in H]
        if any((v*s<0 if s else v!=0) for v,s in zip(val,path)):continue
        rays.add(normal)
    if not rays:return None
    # The sum of all rays realizes every strict generating inequality
    # iff the requested relative-open weight/sign region is nonempty.
    interior=tuple(map(sum,zip(*rays)))
    if min(interior)<=0:return None
    if any((dot(interior,h)*s<=0 if s else dot(interior,h)!=0) for h,s in zip(H,path)):
        return None
    return tuple(sorted(rays))

@lru_cache(maxsize=None)
def cells_for(path):
    rays=rays_for(path);assert rays
    ws=[tuple(sum(r[:i+1]) for i in range(7)) for r in rays]
    forced={}
    for m in range(128):
        x=tuple(sum(w[i] for i in range(7) if m&(1<<i)) for w in ws)
        forced.setdefault(x,[]).append(m)
    # The price order is specified by minimal mask in the forced block.
    gs=sorted(forced.items(),key=lambda kv:min(kv[1]));n=len(gs)
    key=[tuple(sorted(m.bit_count() for m in g)) for x,g in gs]
    # Use the reverse vertex ordering, adding an antichain only when all
    # pairs have both ray signs. This does not presume the first enumerator.
    candidates=[((),())]
    for i in reversed(range(n)):
        x=gs[i][0];allowed=set()
        for j in range(i+1,n):
            y=gs[j][0]
            if min(a-b for a,b in zip(x,y))<0<max(a-b for a,b in zip(x,y)):
                allowed.add(j)
        new=[((i,)+pat,tuple(sorted(key[i]+ks))) for pat,ks in candidates if all(j in allowed for j in pat)]
        candidates.extend(new)
    return n,candidates[1:]

@lru_cache(maxsize=None)
def upper(ks,l,r):
    if len(ks)==1:return 0
    val=fisher_loss(7,ks,l,r)[1]*B
    return (val+U-1)//U

def visit(node,path,l,r,stats):
    if 'prices' in node:
        prices=node['prices'];n,cells=cells_for(path)
        assert len(prices)==n and all(type(i)==int for i in prices)
        assert sum(prices)<7*B
        for pat,ks in cells:assert sum(prices[j] for j in pat)>=upper(ks,l,r)
        stats[0]+=1;stats[1]+=len(cells);stats[2]=max(stats[2],sum(prices))
    elif 'bias' in node:
        m=(l+r)//2;assert l<m<r and len(node['bias'])==2
        visit(node['bias'][0],path,l,m,stats);visit(node['bias'][1],path,m,r,stats)
    else:
        assert set(node)=={'order'} and len(path)<len(H)
        signs={s for s in (-1,0,1) if rays_for(path+(s,))}
        assert signs==set(map(int,node['order']))
        for s in signs:visit(node['order'][str(s)],path+(s,),l,r,stats)

if __name__=='__main__':
    stats=[0,0,-10**50]
    visit(json.loads(Path(sys.argv[1]).read_text()),(),U//1024,U//2,stats)
    print(json.dumps({'terminal_boxes':stats[0],'integer_inequalities':stats[1],
                      'max_price_sum':stats[2],'price_denominator':B,'geometry':'active-minor extreme rays, reverse-order antichains'}))
