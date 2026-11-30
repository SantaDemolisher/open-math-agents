from pathlib import Path
import json
D=Path(__file__).parent
rows=json.loads((D/'five9-unbounded.json').read_text())
counts={}
with (D/'five9-extra-input.txt').open('w') as out:
 for e,w,a,b in rows:
  i=b.index(1000)
  if i in (0,4):cand=[3]
  elif i in (1,3):cand=[1+(1<<h) for h in range(1,32)]
  else:cand=[1+(511<<t) for t in range(1,48)]+[511+(1<<t) for t in range(10,48)]
  for q in cand:
   if q.bit_count()!=w[i]:continue
   z=a.copy();z[i]=q
   if not all(z):raise ValueError(z)
   b0=[p.bit_length() for p in z]
   out.write(' '.join(map(str,e+w+z+b0))+'\n')
   counts[i]=counts.get(i,0)+1
print(counts)
