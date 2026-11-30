"""Exact interval certificate of entropy concavity for four weighted bits.

Every equality pattern of four positive real weights has a positive integer
representative with coordinates <=16; see Four-bit-certificate.txt. Enumerate
all those representatives. Validate curvature with outward-rounded rational
bounds, using scaled integers with denominator U throughout the interval code.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb
import json

N=4
U=1<<54
# Endpoint certificate is uniform in the weights on 0<p<=2^-14.
SMALL=U>>14

def outcomes(weights):
    bins=defaultdict(lambda:[0]*(N+1))
    for bits in range(1<<N):
        value=sum(w for i,w in enumerate(weights) if bits>>i&1)
        bins[value][bits.bit_count()]+=1
    return tuple(sorted(tuple(cs) for cs in bins.values()))

def enumerate_patterns():
    result={}
    for ws in combinations_with_replacement(range(1,17),N):
        pat=outcomes(ws)
        if pat not in result: result[pat]=ws
    return result

def ceildiv(a,b): return -(-a//b)

def add(x,y): return x[0]+y[0],x[1]+y[1]

def mul(x,y):
    a,b=x;c,d=y
    vals=(a*c,a*d,b*c,b*d)
    return min(vals)//U,ceildiv(max(vals),U)

def scale(x,c):
    a,b=x
    return (c*a,c*b) if c>=0 else (c*b,c*a)

def log_series(s):
    """For exact s in [1,2], rigorously enclose ln(s) by its atanh series."""
    z = (s-1)/(s+1)
    total=F(0)
    term=z
    for k in range(19):
        total += 2*term/(2*k+1)
        term *= z*z
    remainder=2*term/(39*(1-z*z))
    lo=total*U
    hi=(total+remainder)*U
    return lo.numerator//lo.denominator,ceildiv(hi.numerator,hi.denominator)

LOG2=log_series(F(2))

@lru_cache(maxsize=None)
def log_at(x):
    """Log at positive dyadic point x/U, using range reduction."""
    assert x>0
    e=x.bit_length()-1-54
    y=F(x,U)/F(2)**e
    assert 1<=y<2
    return add(log_series(y),scale(LOG2,e))

@lru_cache(maxsize=None)
def bernstein_bounds(k,l,r):
    """p^k(1-p)^(N-k) and first two derivatives via product-rule signs."""
    p=(l,r);q=(U-r,U-l)
    def term(i,j):
        t=(U,U)
        for _ in range(i):t=mul(t,p)
        for _ in range(j):t=mul(t,q)
        return t
    j=N-k
    m=term(k,j)
    d1=(0,0)
    if k:d1=add(d1,scale(term(k-1,j),k))
    if j:d1=add(d1,scale(term(k,j-1),-j))
    d2=(0,0)
    if k>=2:d2=add(d2,scale(term(k-2,j),k*(k-1)))
    if k*j:d2=add(d2,scale(term(k-1,j-1),-2*k*j))
    if j>=2:d2=add(d2,scale(term(k,j-2),j*(j-1)))
    return m,d1,d2

@lru_cache(maxsize=None)
def contribution(c,l,r):
    m=d1=d2=(0,0)
    for k,ck in enumerate(c):
        if not ck: continue
        t,u,v=bernstein_bounds(k,l,r)
        m=add(m,scale(t,ck));d1=add(d1,scale(u,ck));d2=add(d2,scale(v,ck))
    # Very small masses may round down to zero at working precision. The exact
    # atom lower bound (l/U)^N yields a log bound without increasing precision.
    if m[0]<=0:
        log_lo=N*log_at(l)[0]
    else:
        log_lo=log_at(m[0])[0]
    log_hi=log_at(min(U,m[1]))[1]
    negative_log=(-log_hi,-log_lo)
    product=mul(d2,negative_log)
    # Positive mass throughout the interval, including a rigorous upper bound.
    abs_floor=max(0,d1[0],-d1[1])
    fisher=abs_floor**2//m[1]
    return product[1]-fisher

def verify(pat):
    counts=Counter(pat)
    tested=0
    leaves=0
    max_upper=None
    work=[(SMALL,U//2)]
    while work:
        l,r=work.pop()
        tested+=1
        upper=sum(frequency*contribution(c,l,r) for c,frequency in counts.items())
        if upper < 0:
            leaves+=1
            max_upper=upper if max_upper is None else max(max_upper,upper)
            continue
        mid=(l+r)//2
        assert l<mid<r, (l,r,pat,upper)
        work.extend(((l,mid),(mid,r)))
    return leaves,tested,max_upper

if __name__=='__main__':
    patterns=enumerate_patterns()
    records=[]
    for pattern,witness in patterns.items():
        leaves,nodes,bound=verify(pattern)
        records.append(dict(witness=witness,leaves=leaves,nodes=nodes,
                            max_upper_numerator=bound))
    print(json.dumps(dict(bits=N,scale=U,small_bias_cutoff='1/16384',patterns=len(patterns),
                          witnesses=records),indent=2))
