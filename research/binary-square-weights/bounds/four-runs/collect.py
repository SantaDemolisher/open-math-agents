"""Recover and directly check the solution integers from the certificate rows."""
import json
from pathlib import Path
import sys
path=Path(sys.argv[1])
r=int(sys.argv[2]);k=int(sys.argv[3]);d=r-1
solutions=[]
for line in path.read_text().splitlines():
    row=list(map(int,line.split()))
    assert len(row)==2*r
    width=row[:r];start=[0]+row[r:-1];H=row[-1]
    assert sum(width)==k and min(width)>=1
    assert all(t+u<s for t,u,s in zip(start,width,start[1:]))
    assert H==(sum((1<<u)-1 for u in width)**2).bit_length()
    n=sum(((1<<u)-1)<<t for u,t in zip(width,start))
    assert n.bit_count()==(n*n).bit_count()==k
    assert (n & ~(n<<1)).bit_count()==r
    assert start[-1]<=d*(1<<(d-1))*H, "An infinite family needs a separate report"
    solutions.append(n)
assert len(set(solutions))==len(solutions)
print(json.dumps(sorted(solutions)))
