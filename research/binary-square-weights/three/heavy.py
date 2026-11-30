"""Exhaust the weight-14 three-coefficient case with both endpoint weights >= 3."""
from functools import lru_cache
from collections import defaultdict, Counter
import json

def w(n):
    return n.bit_count()

@lru_cache(None)
def quotients(a, weight, m):
    """All odd x with w(x)=weight and w(a*x)=m in {2,3} for odd a>1."""
    assert a % 2 and a>1 and m in (2,3)
    span = a.bit_length()*(weight+m-1)
    powers = [1<<i for i in range(span+1)]
    result = []
    residues = defaultdict(list)
    for j in range(1,span+1):
        t = powers[j]+1
        if m==2:
            if t%a==0 and w(t//a)==weight:
                result.append(t//a)
        else:
            for i in residues[(-t)%a]:
                if w((t+powers[i])//a)==weight:
                    result.append((t+powers[i])//a)
            residues[powers[j]%a].append(j)
    return tuple(result)

def middle(x,y):
    # Interchanging the terms covers both signs of the relative shift.
    return {w(p+(q<<j)) for p,q in ((x,y),(y,x)) for j in range(p.bit_length()+1)}

def test(a,b,c):
    k=14
    assert w(a)+w(b)+w(c)==k
    cost=w(a*a)+w(a*b)+w(b*c)+w(c*c)
    if cost>=k:return
    if k-cost in middle(b*b,a*c):
        raise ValueError(('witness',a,b,c,k-cost))

def all_heavy_roots():
    # The odd square classifications supply these roots when input weight >= 3.
    low=[7,23,13,15,47,111]
    counts=Counter()
    for a in low:
        for c in low:
            wb=14-w(a)-w(c)
            assert wb>=2
            # Both endpoints are fixed here. Choose the product with at most three bits.
            for m in (2,3):
                for b in quotients(a,wb,m):
                    test(a,b,c);counts['both_low']+=1
    # One square has weight 5. The other has weight 3, since 4+5 would force
    # two two-bit outer products and a one-bit middle, ruled out modulo eight.
    for a in (7,23):
        for wc in range(3,14-w(a)-1):
            wb=14-w(a)-wc
            for m in (2,3):
                for b in quotients(a,wb,m):
                    for n in (2,3):
                        if 3+5+m+n+1>14:continue
                        for c in quotients(b,wc,n):
                            if w(c*c)!=5:continue
                            test(a,b,c);counts['one_five']+=1
    return counts

if __name__=='__main__':print(json.dumps(all_heavy_roots(),sort_keys=True))
