"""Weight fourteen, both heavy ends; replay without four-bit product enumeration."""
from functools import cache
from collections import Counter
from math import isqrt
from tri_equal_three import classify as equal_three_certificate

w=int.bit_count
SMALL=(7,23,13,15,47,111)
FIVE=(29,31,51,79,91,95,157,223,279,479,727,1471,5793)
counts=Counter()

@cache
def quot(d,k,m):
    assert d>1 and d%2 and m in (2,3)
    u=1
    while w(pow(d,-1,1<<u))<=k:u+=1
    v=1
    if m==3:
        while any(w((1+(1<<i))*pow(d,-1,1<<v)%(1<<v))<=k
                  for i in range(1,u) if (1+(1<<i))%d):v+=1
    hits=set()
    for i in range(u):
        terms=[1+(1<<i)] if m==2 else [1+(1<<i)+(1<<j) for j in range(i+1,v) if i]
        for n in terms:
            if n%d==0 and w(n//d)==k:hits.add(n//d)
    return sorted(hits)

def check(a,b,c,lane):
    assert a%2 and b%2 and c%2 and w(a)+w(b)+w(c)==14
    base=w(a*a)+w(a*b)+w(b*c)+w(c*c)
    for x,y in [(b*b,a*c),(a*c,b*b)]:
        for t in range(y.bit_length()+1):
            assert base+w((x<<t)+y)!=14,(a,b,c,t)
    counts[lane]+=1

def two_three_with_five(a):
    for k in range(2,13-w(a)):
        wc=14-w(a)-k
        for m in (2,3):
            for b in quot(a,k,m):
                for n in (2,3):
                    for c in quot(b,wc,n):
                        if w(c*c)>=5:check(a,b,c,'both small products and large square')

def fixed_other(c):
    k=12-w(c)
    assert k>=3 and 2*k+2+w(c*c)+2+1>14
    for m in (2,3):
        for h in range(1,k):
            a=1+(1<<h)
            for b in quot(a,k,m):check(a,b,c,'binomial small product')
        for b in quot(c,k,m):
            for h in range(1,b.bit_length()):check(1+(1<<h),b,c,'fixed small product')

def main():
    for a in SMALL:
        for c in SMALL:
            k=14-w(a)-w(c)
            for m in (2,3):
                for b in quot(a,k,m):check(a,b,c,'two fixed ends')
    for a in (7,23,3):two_three_with_five(a)
    for c in SMALL+FIVE:fixed_other(c)
    # Two binomial endpoints, at least one small product.
    for h in range(1,10):
        a=1+(1<<h)
        for m in (2,3):
            for b in quot(a,10,m):
                for j in range(1,b.bit_length()):
                    check(a,b,1+(1<<j),'two binomials')
    # Five-square of a ternary root and non-3 binomial endpoint.
    for h in range(2,9):
        a=1+(1<<h)
        for m in (2,3):
            for b in quot(a,9,m):
                for n in (2,3):
                    if m+n>5:continue
                    for c in quot(b,3,n):
                        if w(c*c)==5:check(a,b,c,'unlisted ternary square root')
    # A=3 and a singleton center with w(3b)=2, w(bc)=4.
    for k in range(2,11):
        wc=12-k
        for b in quot(3,k,2):
            for r in range(1,2*wc+w(b*b-1)+1):
                z=(1<<r)-b*b
                if z>0 and z%3==0:
                    c=z//3
                    if w(c)==wc and w(b*c)==4:check(3,b,c,'singleton with two-bit 3b')
    # A=3, square(C) ≥5, product BC weight two, product 3B weight four.
    # Reuse the kernel-verified factor tables through r=43 for wB+wC=12.
    for c,b in [(3,174763),(9,233017),(513,261633),(131585,130561)]:
        assert w(3*b)!=4
    # Both products have four bits, C square of weight three, singleton center.
    # For binomial C=1+2^h with h>=3, b²+3C=4 mod 8; the only other roots are 5,7,23.
    for c in [5,7,23]:
        k=12-w(c)
        for r in range(k*(k+1)//2+w(3*c-1)+1):
            z=(1<<r)-3*c
            if z>0 and isqrt(z)**2==z:assert w(isqrt(z))!=k
    equal_three_certificate()
    print('Eligible tuples per overlapping branch:',dict(counts))

if __name__=='__main__':main()
