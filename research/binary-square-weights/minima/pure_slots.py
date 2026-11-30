"""Exact feasibility of the mandatory even-minimum rules in pure square slots."""
from itertools import combinations,combinations_with_replacement
import ctypes as C,ctypes.util,os,json,sys
from pathlib import Path
lib=C.CDLL(os.getenv('ISL_LIBRARY') or ctypes.util.find_library('isl') or '/opt/homebrew/lib/libisl.dylib')
P=C.c_void_p
def fun(name,ret,*args):
 f=getattr(lib,'isl_'+name);f.restype=ret;f.argtypes=args;return f
ctx=fun('ctx_alloc',P)()
read=fun('set_read_from_str',P,P,C.c_char_p);copy=fun('set_copy',P,P)
inter=fun('set_intersect',P,P,P);free=fun('set_free',P,P);_empty=fun('set_is_empty',C.c_int,P)
string=fun('set_to_str',C.c_char_p,P);simple=fun('set_coalesce',P,P)
def empty(region):
 answer=_empty(region)
 if answer not in (0,1):raise RuntimeError("libisl emptiness query failed")
 return bool(answer)

def search(m,target):
 if target>3*m-4:raise ValueError('outside inverse-sumset range')
 result=[];tested=0;shapes=0
 var=','.join(f'x{i}' for i in range(m))
 def region(cond):
  obj=read(ctx,('{['+var+']:'+cond+'}').encode())
  if not obj:raise ValueError(cond)
  return obj
 for s in combinations(range(target-m+1),m):
  if s[0] or s>tuple(s[-1]-i for i in reversed(s)):continue
  slots={}
  for i,j in combinations_with_replacement(range(m),2):
   slots.setdefault(s[i]+s[j],[]).append((i,j))
  if len(slots)>target:continue
  shapes+=1
  anchor=next(i for i in range(m-1) if s[i]+1==s[i+1])
  base=region(f'x{anchor}=0 and x{anchor+1}=0')
  laws={}
  for d,slot in slots.items():
   if len(slot)==1:continue
   terms=[f'(x{i}+x{j}+{int(i!=j)})' for i,j in slot]
   options=[]
   for n in range(2,len(slot)+1,2):
    for selected in combinations(range(len(slot)),n):
     ref=terms[selected[0]]
     options.append('('+' and '.join(v+('=' if j in selected else '>')+ref for j,v in enumerate(terms))+')')
   laws[d]=region(' or '.join(options))
  for k in range(target-len(slots)+1):
   for ex in combinations(slots,k):
    tested+=1;R=copy(base)
    for d,v in sorted(laws.items(),key=lambda pair:len(slots[pair[0]])):
     if d not in ex:R=inter(R,copy(v))
     if empty(R):break
    if not empty(R):result.append(dict(s=s,e=ex,region=string(R).decode()))
    free(R)
  free(base)
  for v in laws.values():free(v)
 return dict(m=m,target=target,shapes=shapes,tested=tested,survive=result)
if __name__=='__main__':
 m,t=map(int,sys.argv[1:])
 d=search(m,t)
 Path(__file__).with_name(f'pure-{m}-{t}.json').write_text(json.dumps(d,indent=1))
 print(m,t,d['shapes'],d['tested'],len(d['survive']))
