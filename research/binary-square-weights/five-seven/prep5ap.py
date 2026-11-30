from pathlib import Path
from itertools import combinations_with_replacement
from math import comb,prod
import json
D=Path(__file__).parent
finite=[];unbounded=[];nodata=0;maxw=0;maxone=(0,None)
for S,e,w,a in json.loads((D/'five9_rows.json').read_text()):
 P={}
 for i,j in combinations_with_replacement(range(5),2):P.setdefault(i+j,[]).append((i,j))
 B=[1000 if not x else x.bit_length() for x in a]
 for deg,pairs in P.items():
  if deg in e:continue
  W=sum((a[i]*a[j]).bit_count() if a[i] and a[j] else (w[i]*(w[i]+1)//2 if i==j else w[i]*w[j]) for i,j in pairs)
  for i,j in pairs:
   if i==j:B[i]=min(B[i],(W+1)//2)
   else:
    B[i]=min(B[i],W-w[j]+1);B[j]=min(B[j],W-w[i]+1)
 if any(z>b or (q and q.bit_length()>b) for q,z,b in zip(a,w,B)):nodata+=1;continue
 if max(B)==1000:unbounded.append([e,w,a,B]);continue
 mx=max(([comb(b-1,ww-1) if not o else 1 for b,ww,o in zip(B,w,a)]))
 if mx>maxone[0]:maxone=(mx,[e,w,a,B])
 maxw=max(max(B[i]+B[j] for i in range(5) for j in range(i,5)),maxw)
 finite.append((e,w,a,B))
(D/'five9-input.txt').write_text(''.join(' '.join(map(str,e+w+a+B))+'\n' for e,w,a,B in finite))
(D/'five9-unbounded.json').write_text(json.dumps(unbounded))
print('finite',len(finite),'unbounded',len(unbounded),'pruned',nodata,'max product width',maxw,'max single list',maxone)
