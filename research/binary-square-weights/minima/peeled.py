"""Enumerate all normalized in-slot exponent patterns through a fixed modulus."""
from itertools import combinations_with_replacement
from pathlib import Path
import json,sys
import pure_slots as lib
from pure_slots import fun,P,C
sample=fun('set_sample_point',P,P)
coord=fun('point_get_coordinate_val',P,P,C.c_int,C.c_int)
num=fun('val_get_num_si',C.c_long,P)
free_val=fun('val_free',P,P);free_pt=fun('point_free',P,P)
subtract=fun('set_subtract',P,P,P)
def profiles(rec,m,K):
 s=rec['s'];R=lib.read(lib.ctx,rec['region'].encode())
 slots={}
 for i,j in combinations_with_replacement(range(m),2):slots.setdefault(s[i]+s[j],[]).append((i,j))
 def form(i,j):return f'(x{i}+x{j}+{int(i!=j)})'
 var=','.join(f'x{i}' for i in range(m))
 while not lib.empty(R):
  point=sample(lib.copy(R));par=[]
  for i in range(m):
   v=coord(point,3,i);par.append(num(v));free_val(v)
  free_pt(point)
  conditions=[];terms=[]
  forced={i for deg,items in slots.items() if deg not in rec['e'] and len(items)==1 for i in items[0]}
  for degree,ls in sorted(slots.items()):
   ls=list(ls);known=0
   while len(ls)>1:
    vals=[par[i]+par[j]+int(i!=j) for i,j in ls]
    low=min(vals);ix=vals.index(low);i,j=ls[ix]
    if vals.count(low)!=1 or i not in forced or j not in forced:break
    conditions.extend(form(x,y)+'>'+form(i,j) for h,(x,y) in enumerate(ls) if h!=ix)
    known+=1;ls.pop(ix)
   exponent=[par[i]+par[j]+int(i!=j) for i,j in ls]
   ix=min(range(len(ls)),key=lambda z:exponent[z])
   ref=form(*ls[ix]);slot=[]
   for (i,j),e in zip(ls,exponent):
    delta=min(K,e-exponent[ix]);slot.append((i,j,delta))
    conditions.append(form(i,j)+'-'+ref+('>=' if delta==K else '=')+str(delta))
   terms.append((degree,known,slot))
  yield dict(s=s,e=rec['e'],t=par,forced=sorted(forced),slots=terms)
  cell=lib.read(lib.ctx,('{['+var+']:'+' and '.join(conditions)+'}').encode())
  assert cell
  R=subtract(R,cell)
 lib.free(R)
if __name__=='__main__':
 m,target,K=map(int,sys.argv[1:])
 p=Path(__file__).parent
 data=json.loads((p/f'pure-{m}-{target}.json').read_text())
 count=0
 with (p/f'peeled-{m}-{target}-{K}.txt').open('w') as f:
  for row in data['survive']:
   for rec in profiles(row,m,K):
    count+=1
    raw=[m,target,K,len(rec['slots']),*rec['s'],*rec['t']]
    raw += [int(i in rec['forced']) for i in range(m)]
    for degree,known,slot in rec['slots']:
     raw += [degree,int(degree in rec['e']),known,len(slot)]
     for term in slot:raw.extend(term)
    print(*raw,file=f)
 print('Profiles',m,target,K,count,flush=True)
