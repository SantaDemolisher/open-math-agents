"""Enumerate all odd equal-weight-14 solutions with at most three runs of binary ones."""
from itertools import combinations
import json
from pathlib import Path

def weight(x):return x.bit_count()
def ones(k):return (1<<k)-1

def enumerate_three(k=14):
    ans={1:{ones(k)},2:set(),3:set()}
    assert weight(ones(k)**2)==k
    for a in range(1,k):
        x,y=ones(a),ones(k-a)
        border=max(x.bit_length(),(x*x).bit_length(),(2*x*y).bit_length())
        assert weight(x*x)+weight(x*y)+weight(y*y)>k
        for p in range(a+1,border):
            n=x+(y<<p)
            if weight(n*n)==k:ans[2].add(n)
    for first,second in combinations(range(1,k),2):
        a,b,c=first,second-first,k-second
        A,B,C=ones(a),ones(b),ones(c)
        # Every product of two all-one words has weight the larger of their widths.
        assert all(weight(ones(u)*ones(v))==max(u,v) for u,v in ((a,a),(a,b),(b,c),(c,c)))
        # For p,g>=2k+4 the two central terms alone can collide.
        # The four isolated slots plus one central bit already exceed k.
        assert a+c+max(a,b)+max(b,c)+1>k
        for p in range(a+1,2*k+4):
            x,y=A+(B<<p),C
            border=max(x.bit_length(),(x*x).bit_length(),(2*x*y).bit_length())
            assert weight(x*x)+weight(x*y)+weight(y*y)!=k
            for q in range(p+b+1,border):
                n=x+(y<<q)
                if weight(n*n)==k:ans[3].add(n)
        for g in range(b+1,2*k+4):
            x,y=A,B+(C<<g)
            border=max(x.bit_length(),(x*x).bit_length(),(2*x*y).bit_length())
            assert weight(x*x)+weight(x*y)+weight(y*y)!=k
            for p in range(a+1,border):
                n=x+(y<<p)
                if weight(n*n)==k:ans[3].add(n)
    for r, ns in ans.items():
        assert all(x%2 and weight(x)==weight(x*x)==k and weight(x & ~(x<<1))==r for x in ns)
    return {str(r):sorted(ns) for r,ns in ans.items()}

if __name__=='__main__':
    out=enumerate_three()
    p=Path(__file__).with_name('three-runs.json')
    p.write_text(json.dumps(out)+'\n')
    for r,s in out.items():print(r,len(s),max(s),max(s).bit_length())
