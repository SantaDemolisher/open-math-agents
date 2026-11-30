"""Rigorous antichain-price certificate for strict positive seven-weight order.

Generate: python3 seven_order_certificate.py search output.json
Verify:   python3 seven_order_certificate.py verify output.json
Only certificate search needs SciPy. Verification uses Python integer arithmetic.
"""
from functools import lru_cache,reduce
from itertools import product
from math import gcd, floor
import json,sys
from pathlib import Path
import rank_two_certificate as exact
U=exact.U
SCALE=1<<28
N=7
START=U//1024
END=U//2
ROOT=tuple(tuple(int(i==j) for i in range(N)) for j in range(N))
DIFFS=[(-1,-1,1,0,0,0,0),(-1,0,0,0,0,-1,1),(-1,0,0,-1,1,0,0),
       (0,-1,0,0,-1,1,0),(-1,-1,0,1,0,0,0),(0,-1,-1,0,0,0,1),
       (0,0,-1,0,-1,0,1),(-1,0,0,0,-1,1,0)]
TESTS=tuple(tuple(sum(d[j:]) for j in range(N)) for d in DIFFS)

def split(rays,index):
    h=TESTS[index]
    vals=[sum(x*y for x,y in zip(r,h)) for r in rays]
    plus=[(r,v) for r,v in zip(rays,vals) if v>0]
    minus=[(r,-v) for r,v in zip(rays,vals) if v<0]
    if not plus or not minus:
        s=1 if plus else -1 if minus else 0
        return {s:rays}
    zero={r for r,v in zip(rays,vals) if not v}
    for (a,x),(b,y) in product(plus,minus):
        v=tuple(y*i+x*j for i,j in zip(a,b))
        g=reduce(gcd,v);assert g>0
        zero.add(tuple(t//g for t in v))
    return {s:tuple(sorted(zero|{r for r,v in zip(rays,vals) if s*v>0})) for s in (-1,0,1)}

@lru_cache(maxsize=70)
def classes(rays):
    groups={}
    for m in range(1<<N):
        signature=tuple(sum(z*(m>>j).bit_count() for j,z in enumerate(ray)) for ray in rays)
        groups.setdefault(signature,[]).append(m)
    vectors=list(groups);members=list(groups.values());n=len(groups)
    nb=[]
    for i,x in enumerate(vectors):
        future=0
        for j in range(i+1,n):
            y=vectors[j]
            if any(a<b for a,b in zip(x,y)) and any(a>b for a,b in zip(x,y)):
                future|=1<<j
        nb.append(future)
    counts=[sum(1<<(6*m.bit_count()) for m in ms) for ms in members]
    cells=[];hist=[];sizes={}
    def visit(remaining,chosen,h):
        while remaining:
            bit=remaining&-remaining;i=bit.bit_length()-1;remaining-=bit
            hh=h+counts[i];seq=chosen+(i,)
            cells.append(seq);hist.append(sizes.setdefault(hh,len(sizes)))
            visit(remaining&nb[i],seq,hh)
    visit((1<<n)-1,(),0)
    degrees=tuple(tuple(k for k in range(N+1) for _ in range((h>>(6*k))&63)) for h in sizes)
    return n,cells,hist,degrees

@lru_cache(maxsize=None)
def charge(ks,l,r):
    if len(ks)==1:return 0
    up=exact.fisher_loss(N,ks,l,r)[1]
    return -((-up*SCALE)//U)

def check_leaf(rays,l,r,prices):
    n,cells,hist,degrees=classes(rays)
    assert len(prices)==n and all(type(v)==int for v in prices)
    assert sum(prices)<N*SCALE
    costs=[charge(ks,l,r) for ks in degrees]
    for cell,i in zip(cells,hist):
        assert sum(prices[j] for j in cell)>=costs[i]

@lru_cache(maxsize=70)
def matrices(rays):
    import numpy as np
    from scipy.sparse import csr_matrix
    n,cells,hist,ds=classes(rays);col=[];ip=[0];single=[]
    for ix,cell in enumerate(cells):
        if len(cell)==1:single.append(ix)
        col.extend(cell);ip.append(len(col))
    mat=csr_matrix((np.ones(len(col)),col,ip),shape=(len(cells),n))
    return mat,np.array(hist),np.array(single),set(single)

def candidate(rays,l,r):
    import numpy as np
    from scipy.optimize import linprog
    n,cells,hist,degs=classes(rays)
    mat,ix,single,active=matrices(rays)
    costs=np.array([charge(ks,l,r) for ks in degs],dtype=float)[ix]/SCALE
    # A restricted dual LP supplies a lower bound. New constraints are
    # added until a complete rational price check succeeds or infeasibility
    # of total budget N on this cone/interval is detected.
    idx=sorted(active);lower=0
    for _ in range(35):
        res=linprog(np.ones(n),A_ub=-mat[idx],b_ub=-costs[idx],bounds=(None,None))
        assert res.success
        lower=res.fun
        if lower>7.000001:return None,lower
        # Round upward and charge any remaining shortfall to every group.
        ii=np.ceil(res.x*SCALE).astype(np.int64)
        need=int(round(max(0.,np.max(costs*SCALE-mat@ii))))
        vals=[int(v)+need for v in ii]
        if sum(vals)<N*SCALE:
            check_leaf(rays,l,r,vals)
            return vals,lower
        delta=costs-mat@res.x
        bad=np.flatnonzero(delta>1e-8)
        if len(bad)==0:return None,lower
        chosen=bad[np.argsort(delta[bad])[-min(len(bad),70):]]
        count=len(active);active.update(map(int,chosen))
        if len(active)==count:break
        idx=sorted(active)
    return None,lower

def generate(rays,depth,l,r,level=0):
    prices,lower=candidate(rays,l,r)
    if prices is not None:return {'prices':prices}
    # Near an obstruction to the relaxed LP, refine the imposed subset order.
    # A small positive margin also avoids arbitrarily fine bias intervals.
    midpoint=(l+r)//2;assert l<midpoint<r
    if r-l<=U//16 and depth<len(TESTS):
        _,score=candidate(rays,midpoint,midpoint)
        if score>=6.88:
            sz=split(rays,depth)
            return {'order':{str(s):generate(sub,depth+1,l,r,level+1) for s,sub in sz.items()}}
    assert r-l>U//262144,(depth,l/U,r/U,lower)
    return {'bias':[generate(rays,depth,l,midpoint,level+1),
                    generate(rays,depth,midpoint,r,level+1)]}

def verify(node,rays,depth,l,r,stats):
    if set(node)=={'prices'}:
        check_leaf(rays,l,r,node['prices'])
        stats[0]+=1;stats[1]=max(stats[1],sum(node['prices']));stats[2]=max(stats[2],depth)
    elif set(node)=={'order'}:
        branches=split(rays,depth)
        assert set(map(int,node['order']))==set(branches)
        for s,sub in branches.items():verify(node['order'][str(s)],sub,depth+1,l,r,stats)
    else:
        assert set(node)=={'bias'} and len(node['bias'])==2
        mid=(l+r)//2;assert l<mid<r
        verify(node['bias'][0],rays,depth,l,mid,stats)
        verify(node['bias'][1],rays,depth,mid,r,stats)

if __name__=='__main__':
    mode,path=sys.argv[1],Path(sys.argv[2])
    if mode=='search':
        tree=generate(ROOT,0,START,END)
        path.write_text(json.dumps(tree,separators=(',',':'))+'\n')
    else:
        assert mode=='verify'
        tree=json.loads(path.read_text())
    stats=[0,-10**20,0];verify(tree,ROOT,0,START,END,stats)
    print(json.dumps({'terminal_boxes':stats[0],'largest_price_sum_numerator':stats[1],
                      'scaled_curvature_upper_numerator':stats[1]-N*SCALE,
                      'maximum_order_comparisons':stats[2],'price_denominator':SCALE}))
