"""Check exact row-space signatures and interval curvature of each six-bit law."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
import hashlib
import json
import sys

import four_bit_curvature as curv

@lru_cache(maxsize=None)
def bit_forms(comp):
    groups=[g for g,m in enumerate(comp) for _ in range(m)]
    return [tuple(sum(bool(mask&(1<<i)) for i,g in enumerate(groups) if g>=j)
                  for j in range(len(comp))) for mask in range(1<<sum(comp))]

def check_law(comp,rows,law):
    k=len(comp)
    pivots=[next(j for j,v in enumerate(row) if v) for row in rows]
    assert pivots==sorted(set(pivots)) and all(row[p]>0 for row,p in zip(rows,pivots))
    assert all(row[q]==0 for row,p in zip(rows,pivots) for q in pivots if p!=q)
    free=[j for j in range(k) if j not in pivots]
    # Functionals on rational kernel coordinates, independently of the C++ common denominator.
    columns=[[Fraction(int(j==t)) for t in free] for j in range(k)]
    for row,p in zip(rows,pivots):
        columns[p]=[Fraction(-row[t],row[p]) for t in free]
    # Incremental subset-sum signatures avoid repeated scalar matrix products.
    groups=[g for g,m in enumerate(comp) for _ in range(m)]
    base_w=[tuple(sum(col[t] for col in columns[:g+1]) for t in range(len(free))) for g in groups]
    scores=[tuple(Fraction(0) for _ in free)]
    for w in base_w:
        scores += [tuple(x+y for x,y in zip(z,w)) for z in scores]
    counts={}
    for mask,s in enumerate(scores):
        counts.setdefault(s,[0]*(curv.N+1))[mask.bit_count()]+=1
    assert tuple(sorted(tuple(c) for c in counts.values())) == law
    return law

def decode(row,n):
    comp,rows,vals=row.split('|')
    comp=tuple(map(int,comp.split()))
    assert all(m>0 for m in comp) and sum(comp)==n
    a=tuple(map(int,rows.split()));k=len(comp)
    assert len(a)%k==0
    rows=tuple(a[j:j+k] for j in range(0,len(a),k))
    law=tuple(sorted(tuple((int(z)>>(5*j))&31 for j in range(n+1)) for z in vals.split()))
    return comp,rows,law

def run(n,src):
    folder=Path(__file__).parent
    curv.N=n
    curv.SMALL=curv.U>>{4:14,5:18,6:22}[n]
    seen=set(); leaves=nodes=0; worst=None
    for line in src.read_text().splitlines():
        comp,rows,law=decode(line,n)
        check_law(comp,rows,law)
        assert law not in seen
        seen.add(law)
        count,total,bound=curv.verify(law)
        leaves+=count;nodes+=total
        worst=bound if worst is None else max(bound,worst)
    if n==4:
        assert seen==set(curv.enumerate_patterns())
    if n==5:
        witnesses=[tuple(map(int,r.split('|')[0].split())) for r in (folder/'five_patterns.txt').read_text().splitlines()]
        assert seen=={curv.outcomes(w) for w in witnesses}
    return dict(bits=n,flat_list_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),patterns=len(seen),
                leaves=leaves,nodes=nodes,worst_upper_numerator=worst,scale=curv.U,small_bias_cutoff=str(Fraction(curv.SMALL,curv.U)))

if __name__=='__main__':
    print(json.dumps(run(int(sys.argv[1]),Path(sys.argv[2])),indent=2))
