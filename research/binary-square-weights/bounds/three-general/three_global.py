"""Exact affine digit-weight laws for X² and X(2^c-1), for every two-run X."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import two_run_polyhedra as isl

variables=('a','b','g','c')
def const(d):return (0,0,0,0,d)
def add(v,w):return tuple(x+y for x,y in zip(v,w))
def neg(v):return tuple(-x for x in v)
def minus(v,w):return add(v,neg(w))
def show(v):
    terms=[str(z)+'*'+x for z,x in zip(v,variables) if z]
    return '('+'+'.join(terms+[str(v[-1])])+')'
def parse(condition):
    r=isl.read(isl.ctx,('{ [a,b,g,c] : '+condition+' }').encode())
    if not r:raise ValueError(condition)
    return r
def section(R,cond):
    S=isl.intersect(isl.copy(R),parse(cond))
    answer=isl.empty(S)
    if answer not in (0,1):raise RuntimeError('integer feasibility failed')
    if answer:isl.free(S);return None
    return S
A=(1,0,0,0,0); B=(0,1,0,0,0); G=(0,0,1,0,0); C=(0,0,0,1,0)
one=[(const(0),-1),(A,1),(add(A,G),-1),(add(add(A,G),B),1)]
sq=[(add(add(x,y),const(int(i!=j))),s*t) for i,(x,s) in enumerate(one) for j,(y,t) in enumerate(one[:i+1])]
prod=[(add(x,y),s*t) for x,s in one for y,t in [(const(0),-1),(C,1)]]
def laws(terms,R,remaining,last,carry,weight,leaf):
    if not remaining:
        assert carry>=0
        leaf(R,add(weight,const(carry.bit_count())))
        return
    for k in remaining:
        ex,sign=terms[k]
        rest=[j for j in remaining if j!=k]
        cond=[show(ex)+('<' if j<k else '<=')+show(terms[j][0]) for j in rest]
        order=section(R,' and '.join(cond) or '1=1')
        if not order:continue
        diff=minus(ex,last)
        cut=(carry if carry>=0 else -1-carry).bit_length()
        for d in range(cut+1):
            tail=d==cut
            cell=section(order,show(diff)+('>=' if tail else '=')+str(d))
            if not cell:continue
            low=minus(diff,const((-1-carry).bit_count())) if tail and carry<0 else const((carry%(1<<d)).bit_count())
            laws(terms,cell,rest,ex,carry//(1<<d)+sign,add(weight,low),leaf)
            isl.free(cell)
        isl.free(order)
def main():
    domain=parse('a>=1 and b>=1 and g>=1 and c>=1')
    paths=[];squares=0
    def square_leaf(R,w):
        nonlocal squares
        squares+=1
        def product_leaf(S,z):
            score=minus(add(w,z),add(A,B))
            bad=section(S,show(score)+'<2')
            if bad:raise ValueError(isl.to_str(bad).decode(),score)
            paths.append(dict(region=isl.to_str(S).decode(),square=w,product=z))
        laws(prod,R,list(range(1,len(prod))),const(0),1,const(0),product_leaf)
    laws(sq,domain,list(range(1,len(sq))),const(0),1,const(0),square_leaf)
    isl.free(domain)
    print(squares,'square regions;',len(paths),'joint leaves; minimum surplus at least two.')
    out=Path(__file__).with_name('three-laws.json');out.write_text(json.dumps(paths,indent=1)+'\n')
if __name__=='__main__':main()
