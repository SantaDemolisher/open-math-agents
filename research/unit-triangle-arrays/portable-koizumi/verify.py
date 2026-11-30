"""Independent integer verifier for a claimed Euclidean N-avoiding maximum."""
import ast
import itertools
import math
import re
import subprocess
import sys
from pathlib import Path

N = int(sys.argv[1])
log = Path(sys.argv[2])
line = next(x for x in reversed(log.read_text().splitlines()) if x.startswith("witness"))
W = [ast.literal_eval(p) for p in re.findall(r"\([^)]*\)", line)]
limit = len(W)

def dist(p,q):
    return sum((a-b)**2 for a,b in zip(p,q))

def valid(a,b,c):
    s = abs(a[0]*(b[1]-c[1])+b[0]*(c[1]-a[1])+c[0]*(a[1]-b[1]))
    return (s-2*N)**2 > 4*max(dist(a,b),dist(b,c),dist(c,a))

assert len(set(W))==limit and all(valid(*t) for t in itertools.combinations_with_replacement(W,3))
print("witness verified",limit,flush=True)
nodes=0

def check(fixed,left):
    global nodes
    nodes+=1
    if len(left)+len(fixed)<=limit: return
    assert len(fixed)<=limit
    # Every independent color class intersects an admissible completion at most once.
    classes=[]
    def pair(p,q):
        return dist(p,q)<=D and all(valid(p,q,r) for r in fixed)
    for p in left:
        for c in classes:
            if all(not pair(p,q) for q in c):
                c.append(p)
                break
        else:
            classes.append([p])
    if len(classes)+len(fixed)<=limit: return
    # Enumerate by the LAST color occupied, then by that color's unique member.
    for i in range(limit-len(fixed),len(classes)):
        before=list(itertools.chain.from_iterable(classes[:i]))
        for p in classes[i]:
            check(fixed+[p],[q for q in before if pair(p,q)])

for u in range(1,N):

    for v in range(u+1):
        D=u*u+v*v
        if D>=N*N: continue
        a,b=(0,0),(u,v)
        points=[(x,y) for x in range(-math.isqrt(D),math.isqrt(D)+1)
                for y in range(-math.isqrt(D),math.isqrt(D)+1)]
        check([a,b],[p for p in points if p!=a and p!=b and max(dist(p,a),dist(p,b))<=D and valid(a,b,p)])
print("upper bound verified",limit,"nodes",nodes,flush=True)
