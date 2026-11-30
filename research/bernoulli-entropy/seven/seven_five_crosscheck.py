"""Reconstruct evenly spaced five-value rows and cross-check with the Python interval engine."""
from pathlib import Path
import sys,json,hashlib
import four_bit_curvature as curv
import flat_curvature as flats

p=Path(sys.argv[1]);rows=p.read_text().splitlines();n=7
assert len(rows)==52642
assert hashlib.sha256(p.read_bytes()).hexdigest()=='690367f88d7c228c0c9ab558c0e0014c57b01a58a3a1c85305a916bccf3288d9'
ids={i*(len(rows)-1)//40 for i in range(41)}
curv.N=n;curv.SMALL=curv.U//1024
leaves=0;worst=None
for i in sorted(ids):
    cs,r,z=rows[i].split('|');comp=tuple(map(int,cs.split()));assert len(comp)==5
    coords=tuple(map(int,r.split()));k=len(comp);assert len(coords)%k==0
    basis=tuple(coords[i:i+k] for i in range(0,len(coords),k))
    law=tuple(sorted(tuple((int(x)>>(6*j))&63 for j in range(n+1)) for x in z.split()))
    flats.check_law(comp,basis,law)
    l,_,b=curv.verify(law);leaves+=l;worst=b if worst is None else max(worst,b)
print(json.dumps({'independently_checked_rows':len(ids),'leaves':leaves,'max_upper':worst,'scale':curv.U}))
