"""Exclude all three-run integers larger than the proposed maximum at k>=6."""
import time,sys
from pathlib import Path
import two_run_polyhedra as isl

names='abcxy';zero=(0,)*6
def unit(i):
    return tuple(int(q==i) for q in range(6))
def add(v,w):return tuple(x+y for x,y in zip(v,w))
def diff(v,w):return tuple(x-y for x,y in zip(v,w))
def cst(d):return (0,0,0,0,0,d)
def show(v):return '('+'+'.join([str(i)+'*'+s for s,i in zip(names,v) if i]+[str(v[-1])])+')'
def parse(cond):
    r=isl.read(isl.ctx,('{[a,b,c,x,y]:'+cond+'}').encode())
    if not r:raise ValueError(cond)
    return r
def section(R,rule):
    s=isl.intersect(isl.copy(R),isl.copy(rule))
    val=isl.empty(s)
    if val not in (0,1):raise RuntimeError('exact emptiness failure')
    if val:isl.free(s);return None
    return s
from functools import lru_cache
@lru_cache(None)
def rule(s):return parse(s)
a,b,c,x,y=[unit(i) for i in range(5)]
k=add(add(a,b),c);p=add(a,x);q=add(add(p,b),y)
exp=[zero,a,p,add(p,b),q,add(q,c)]
sign=[-1,1,-1,1,-1,1]
terms=[(add(add(e,f),cst(i!=j)),sign[i]*sign[j]) for i,e in enumerate(exp) for j,f in enumerate(exp[:i+1])]
# Use minimal elements of the pair-sum partial order. Since adjacent endpoints
# differ by >=1, moving either index up strictly increases its raw exponent,
# except for a possible tie from the diagonal offset. Break ties by original index.
pairs=[(i,j) for i in range(6) for j in range(i+1)]
pre=[sum(1<<h for h,(u,v) in enumerate(pairs) if (u<i or v<j) and u<=i and v<=j) for i,j in pairs]
clock=time.monotonic();nodes=leaves=0
hits=[]
def go(R,mask,last,carry,W):
    global nodes,leaves
    nodes+=1
    if nodes%100000==0:print('nodes',nodes,'leaves',leaves,'seconds',round(time.monotonic()-clock),flush=True)
    if not mask:
        assert carry>=0
        value=add(W,cst(carry.bit_count()))
        check=section(R,rule(show(value)+'='+show(k)))
        if check:
            if mode=='maximum':raise RuntimeError('unexpected equal-weight family',isl.to_str(check).decode())
            hits.append(isl.to_str(check).decode());isl.free(check)
        leaves+=1;return
    choices=[i for i in range(21) if mask>>i&1 and not mask&pre[i]]
    for i in choices:
        e,s=terms[i]
        tests=[show(diff(e,terms[j][0]))+('<0' if j<i else '<=0') for j in choices if j!=i]
        order=section(R,rule(' and '.join(tests) or '1=1'))
        if not order:continue
        gap=diff(e,terms[last][0])
        cut=(carry if carry>=0 else -1-carry).bit_length()
        for d in range(cut+1):
            tail=d==cut
            v=diff(gap,cst((-1-carry).bit_count())) if tail and carry<0 else cst((carry%(1<<d)).bit_count())
            nextW=add(W,v)
            test=show(gap)+('>=' if tail else '=')+str(d)+' and '+show(diff(nextW,k))+'<=0'
            S=section(order,rule(test))
            if not S:continue
            go(S,mask^(1<<i),i,carry//(1<<d)+s,nextW)
            isl.free(S)
        isl.free(order)
mode=sys.argv[1] if len(sys.argv)>1 else 'maximum'
def main():
    K=show(k);P=show(p);Q=show(q);L=show(add(q,c))
    domain='a>=1 and b>=1 and c>=1 and x>=1 and y>=1 and '+K+'>=6'
    if sys.argv[1:] and sys.argv[1]=='example':
        # No member of this one-parameter family may have weight different
        # from k. Verified separately using a direct binary decomposition.
        raise SystemExit('use the direct witness proof')
    # Both separations are impossible by the two-run product surplus inequality.
    prune=f'({Q}<2*{P}+2b or {Q}<{P}+b+c+1) and ({P}<2a or {P}<a+b+y+c+1)'
    larger=f'({L}>3*{K}-7 or ({L}=3*{K}-7 and (c>=2 or (c=1 and y<{K}-3))))'
    if mode=='maximum':cond=domain+' and '+prune+' and '+larger
    elif mode=='witness':cond=domain+' and a=1 and c=1 and x=b-2 and y=b-1'
    elif mode=='all':cond='a>0 and b>0 and c>0 and x>0 and y>0'
    else:raise ValueError(mode)
    R=parse(cond)
    go(R,(1<<21)-2,0,1,zero)
    if mode=='maximum':print(nodes,'nodes;',leaves,'terminal cells; no larger equal-weight square.',flush=True)
    else:
        print(nodes,'nodes;',leaves,'terminal cells;',len(hits),'equality regions.',flush=True)
        import json
        Path(__file__).with_name('three-'+mode+'-cells.json').write_text(json.dumps(hits,indent=1)+'\n')
    isl.free(R)
if __name__=='__main__':main()
