"""Exact finite residual for rank-two, triple-fiber weighted Bernoulli laws."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
import json
import two_minimum_boundary as box

U=box.U
def patterns():
    blocks=[(a,b) for a in range(7) for b in range(7) if a+b]
    for gs in combinations_with_replacement(blocks,3):
        # Pure positive and pure negative axes cannot have the same positive-weight sum.
        if any(a==0 for a,b in gs) and any(b==0 for a,b in gs):continue
        # Global complementation reflects all three binary patterns.
        if gs>tuple(sorted((b,a) for a,b in gs)):continue
        sizes=[max(a+d,b+c) for (a,b),(c,d) in combinations(gs,2)]
        if sum(z<=6 for z in sizes)<2:continue
        n=sum(a+b for a,b in gs)
        assert n<=24
        if n>6:yield gs

def expansion(gs):
    # F(d,ks) stands for -pq times a full multiway merge-loss Hessian.
    # Start with the three isolated pair directions, already summed over all
    # assignments to the unaffected block. Correct the two saturated triplets.
    terms=Counter();n=sum(a+b for a,b in gs)
    for (a,b),(c,d) in combinations(gs,2):
        terms[a+b+c+d,tuple(sorted((a+d,b+c)))]+=1
    for orientations in (gs,tuple((b,a) for a,b in gs)):
        all_zero=sum(b for a,b in orientations)
        ks=tuple(sorted(all_zero+a-b for a,b in orientations))
        terms[n,ks]+=1
        for ab in combinations(ks,2):terms[n,tuple(ab)]-=1
    return tuple(sorted((d,ks,v) for (d,ks),v in terms.items() if v))

@lru_cache(maxsize=None)
def interval_ingredients(l,r):
    p=(l,r);q=(U-r,U-l)
    ratio=box.div(p,q)
    logqp=box.logratio(q,p)
    powers=[(U,U)]
    for _ in range(24):powers.append(box.mul(powers[-1],ratio))
    return logqp,powers

@lru_cache(maxsize=None)
def fisher_loss(D,ks,l,r):
    """Enclose -pq L'' using full log-sum and conditional variance formulas."""
    atoms,t=box.atoms(D-1,l,r)
    logqp,powers=interval_ingredients(l,r)
    j=ks[0]
    Z=(0,0)
    for k in ks:Z=box.add(Z,powers[k-j])
    assert Z[0]>=U
    logz=(max(0,box.logpoint(Z[0])[0]),box.logpoint(Z[1])[1])
    logterms=(0,0)
    for k in ks:
        lam=box.add(logz,box.scale(logqp,k-j))
        logterms=box.add(logterms,box.mul(atoms[k][1],lam))
    numerator=(0,0)
    for a,b in combinations(ks,2):
        assert j<=a<=b<=D
        term=box.scale(box.mul(atoms[b][0],powers[a-j]),(a-b)**2)
        numerator=box.add(numerator,term)
    return box.add(box.neg(box.mul(t,logterms)),box.div(numerator,box.mul(Z,t)))

def main():
    grouped={}
    for gs in patterns():
        n=sum(a+b for a,b in gs)
        grouped[n,expansion(gs)]=gs
    stats={}; total=0;worst=None
    for (n,terms),gs in grouped.items():
        bysize=stats.setdefault(n,{'expansions':0,'leaves':0,'max_upper':None})
        todo=[(U//2048,U//2)]
        while todo:
            l,r=todo.pop();upper=-n*U
            for d,ks,v in terms:
                upper+=box.scale(fisher_loss(d,ks,l,r),v)[1]
            if upper<0:
                bysize['leaves']+=1;total+=1
                current=bysize['max_upper']
                bysize['max_upper']=upper if current is None else max(upper,current)
                worst=upper if worst is None else max(worst,upper)
            else:
                mid=(l+r)//2
                assert l<mid<r,(n,gs,terms,l,r,upper)
                todo.extend(((l,mid),(mid,r)))
        bysize['expansions']+=1
    print(json.dumps({'patterns_after_symmetry':sum(1 for _ in patterns()),'distinct_expansions':len(grouped),
          'scale':U,'left_bias':'1/2048','right_bias':'1/2','total_leaves':total,
          'largest_t_entropy_curvature_upper':worst,'by_active_dimension':stats},indent=2))

if __name__=='__main__':main()
