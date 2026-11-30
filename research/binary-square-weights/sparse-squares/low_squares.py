"""Exact classification of sparse squares for a prescribed number of odd binary runs."""
import sys,time,json
from functools import lru_cache
from pathlib import Path
import two_run_polyhedra as isl

def classify(r,T,weight_cap=None):
    nvars=2*r-1
    names=[f'x{i}' for i in range(nvars)]
    zero=(0,)*(nvars+1)
    def cst(d):return zero[:-1]+(d,)
    def add(v,w):return tuple(x+y for x,y in zip(v,w))
    def diff(v,w):return tuple(x-y for x,y in zip(v,w))
    @lru_cache(None)
    def show(v):
        return '('+'+'.join([str(a)+'*'+s for a,s in zip(v,names) if a]+[str(v[-1])])+')'
    def parse(cond):
        p=isl.read(isl.ctx,('{['+','.join(names)+']:'+cond+'}').encode())
        if not p:raise ValueError(cond)
        return p
    @lru_cache(None)
    def rule(cond):return parse(cond)
    def section(R,cond):
        S=isl.intersect(isl.copy(R),isl.copy(rule(cond)))
        val=isl.empty(S)
        if val not in (0,1):raise RuntimeError('integer feasibility failed')
        if val:isl.free(S);return None
        return S
    exp=[tuple(int(i<j) for i in range(nvars))+(0,) for j in range(2*r)]
    pairs=[(i,j) for i in range(2*r) for j in range(i+1)]
    pre=[sum(1<<h for h,(u,v) in enumerate(pairs) if (u<i or v<j) and u<=i and v<=j) for i,j in pairs]
    terms=[(add(add(exp[i],exp[j]),cst(int(i!=j))),(-1)**(i+j)) for i,j in pairs]
    nterms=len(terms);nodes=leaves=0
    cells=[[] for _ in range(T+1)]
    def go(R,mask,last,carry,W):
        nonlocal nodes,leaves
        nodes+=1
        if not mask:
            assert carry>=0
            weight=show(add(W,cst(carry.bit_count())))
            leaves+=1
            for m in range(1,T+1):
                S=section(R,weight+'='+str(m))
                if S:cells[m].append(isl.to_str(S).decode());isl.free(S)
            return
        frontier=[i for i in range(nterms) if mask>>i&1 and not mask&pre[i]]
        for i in frontier:
            e,s=terms[i]
            tests=[show(diff(e,terms[j][0]))+('<0' if j<i else '<=0') for j in frontier if j!=i]
            order=section(R,' and '.join(tests) or '1=1')
            if not order:continue
            gap=diff(e,terms[last][0]);cut=(carry if carry>=0 else -1-carry).bit_length()
            # n has length L=sum x_j. If its current place e<=2L-2,
            # at least one output bit remains at or above e.
            reserve=1 if any(e[j]<2 for j in range(nvars)) and sum(2-e[j] for j in range(nvars))>=e[-1]+2 else 0
            for d in range(cut+1):
                tail=d==cut
                v=diff(gap,cst((-1-carry).bit_count())) if tail and carry<0 else cst((carry%(1<<d)).bit_count())
                new=add(W,v)
                test=show(gap)+('>=' if tail else '=')+str(d)+' and '+show(new)+'<='+str(T-reserve)
                S=section(order,test)
                if S:go(S,mask^(1<<i),i,carry//(1<<d)+s,new);isl.free(S)
            isl.free(order)
    domain=' and '.join(s+'>0' for s in names)
    if weight_cap:domain+=' and '+'+'.join(names[::2])+'<='+str(weight_cap)
    R=parse(domain)
    go(R,(1<<nterms)-2,0,1,zero);isl.free(R)
    return dict(r=r,target=T,nodes=nodes,leaves=leaves,cells=cells)
if __name__=='__main__':
    r,T=map(int,sys.argv[1:3]);cap=int(sys.argv[3]) if len(sys.argv)>3 else None;data=classify(r,T,cap)
    print(r,T,data['nodes'],data['leaves'],[len(x) for x in data['cells']],flush=True)
    p=Path(__file__).with_name(f'low-{r}-{T}'+(f'-w{cap}' if cap else '')+'.json')
    p.write_text(json.dumps(data,indent=1)+'\n')
