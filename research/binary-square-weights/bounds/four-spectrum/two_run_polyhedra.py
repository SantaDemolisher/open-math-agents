"""Exact Presburger classification of equal digit sums with two binary runs.

The polyhedra are sets of integer triples (a,b,g), with a and b the low and
high run lengths, separated by g zero bits. Requires libisl, not an optimizer.
"""
import ctypes as C
import ctypes.util
import os
from pathlib import Path

lib=C.CDLL(os.getenv('ISL_LIBRARY') or C.util.find_library('isl') or '/opt/homebrew/lib/libisl.dylib')
P=C.c_void_p
def bind(symbol,returns,*args):
    f=getattr(lib,'isl_'+symbol);f.restype=returns;f.argtypes=args
    return f
ctx=bind('ctx_alloc',P)()
read=bind('set_read_from_str',P,P,C.c_char_p)
copy=bind('set_copy',P,P)
intersect=bind('set_intersect',P,P,P)
union=bind('set_union',P,P,P)
empty=bind('set_is_empty',C.c_int,P)
free=bind('set_free',P,P)
simplify=bind('set_coalesce',P,P)
to_str=bind('set_to_str',C.c_char_p,P)
sub=bind('set_subtract',P,P,P)
def parse(cond):
    result=read(ctx,('{ [a,b,g] : '+cond+' }').encode())
    if not result:raise ValueError(cond)
    return result
def section(region,condition):
    R=intersect(copy(region),parse(condition))
    if empty(R):free(R);return None
    return R
# Affine forms, coefficient order (a,b,g,constant).
def add(x,y):return tuple(i+j for i,j in zip(x,y))
def minus(x,y):return tuple(i-j for i,j in zip(x,y))
def scale(x,y):return tuple(x*i for i in y)
def const(c):return (0,0,0,c)
def show(v):return '('+'+'.join(s+'*'+str(x) for s,x in zip(('a','b','g','1'),v) if x) +')' if any(v) else '0'
# n = 2^(a+b+g) - 2^(a+g) + 2^a - 1. Expand the square.
endpoints=[(const(0),-1),((1,0,0,0),1),((1,0,1,0),-1),((1,1,1,0),1)]
terms=[]
for i,(x,s) in enumerate(endpoints):
    for j,(y,t) in enumerate(endpoints[:i+1]):
        terms.append((add(add(x,y),const(int(i!=j))),s*t))
assert terms[0]==(const(0),1)
solution=parse('0=1')
leaves=0
paths=[]
def run(R,remaining,last,carry,bits,path=()):
    global solution,leaves
    if not remaining:
        assert carry>=0
        final=add(bits,const(carry.bit_count()))
        paths.append((path,to_str(R).decode(),final,carry))
        out=section(R,show(final)+'=a+b')
        if out:solution=union(solution,out)
        leaves+=1
        return
    for k in remaining:
        ek,sk=terms[k]
        rest=tuple(i for i in remaining if i!=k)
        conditions=[show(ek)+('<' if j<k else '<=')+show(terms[j][0]) for j in rest]
        ordered=section(R,' and '.join(conditions) if conditions else '1=1')
        if not ordered:continue
        delta=minus(ek,last)
        # For delta>=cut the low bits of any carry occupy a stable interval.
        cut=(carry if carry>=0 else -1-carry).bit_length()
        for d in range(cut+1):
            tail=d==cut
            r=section(ordered,show(delta)+('>=' if tail else '=')+str(d))
            if not r:continue
            if tail and carry<0:
                got=minus(delta,const((-1-carry).bit_count()))
                nxt=-1
            else:
                got=const((carry % (1<<d)).bit_count())
                nxt=carry//(1<<d)
            run(r,rest,ek,nxt+sk,add(bits,got),path+((k,carry,d,tail,nxt),));free(r)
        free(ordered)
def main():
    global solution
    start=parse('a>=1 and b>=1 and g>=1')
    run(start,tuple(range(1,10)),terms[0][0],1,const(0))
    free(start);solution=simplify(solution)
    claimed=parse('a>=1 and b>=1 and g>=1 and ((b<g and g<a-b) or (2g=a and b>=a and 2b<=3a-4) or (2g=b and b>=4 and b<a and 2a<=3b))')
    for one,two in ((solution,claimed),(claimed,solution)):
        difference=sub(copy(one),copy(two))
        if not empty(difference):raise AssertionError(to_str(difference).decode())
        free(difference)
    free(claimed)
    print('Feasible carry leaves:',leaves)
    print(to_str(solution).decode())
    return solution
if __name__=='__main__':main()
