"""Exact terminal checks for every odd two-block candidate of weight fourteen."""
from pathlib import Path
from itertools import combinations, product
from collections import defaultdict
from math import gcd,prod
import json
import certify_binomial as binary

ROOT=Path(__file__).resolve().parent
E3=[7,23]  # other E3 roots have two input bits
E4=[13,15,47,111]
E5=[29,31,51,79,91,95,157,223,279,479,727,1471,5793]
def terminal(a,b):
    if a.bit_count()+b.bit_count()==14 and (a*a).bit_count()+(a*b).bit_count()+(b*b).bit_count()==14:
        raise AssertionError(('witness',a,b))
def double():
    data=json.loads((ROOT/'fermat-factors.json').read_text())
    known={2}
    for p,rows in sorted((int(k),v) for k,v in data['primes'].items()):
        if p==2:continue
        assert len(rows)==len({q for q,e,a in rows})
        assert prod(q**e for q,e,a in rows)==p-1
        for q,e,a in rows:
            assert q in known and e>0 and pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
        known.add(p)
    rows=0
    for t in range(2,94):
        c=(1<<t)+1
        fs=[(int(q),e) for q,e in data['factors'][str(t)].items()]
        assert all(q in known and e>0 for q,e in fs) and prod(q**e for q,e in fs)==c
        for powers in product(*(range(e+1) for q,e in fs)):
            a=prod(q**j for (q,e),j in zip(fs,powers)); b=c//a
            if 1<a<=b: terminal(a,b);rows+=1
    return rows
def triple():
    roots=set(E3+E4+E5)
    roots.update(1+(1<<i)+(1<<j) for i,j in combinations(range(1,183),2))
    powers=[1<<i for i in range(183)]
    count=0
    for a in roots:
        positions=defaultdict(list)
        for j in range(1,183):
            r=powers[j]%a
            for i in positions.get((-1-r)%a,()):
                c=1+powers[i]+powers[j];b,rem=divmod(c,a)
                assert rem==0
                terminal(a,b);count+=1
            positions[r].append(j)
    return count
def small_squares():
    small=sorted(set(E3+E4+E5))
    for a,b in product(small,repeat=2): terminal(a,b)
    return len(small)**2
def fixed(a):
    w=14-a.bit_count(); mmax=14-(a*a).bit_count()-6
    by={}
    for m in range(2,mmax+1):
        span=a.bit_length()*(w+m-1)
        vals=[]
        # Enumerate m-1 positive exponents; the highest possible span is under 100 here.
        for es in combinations(range(1,span+1),m-1):
            c=1+sum(1<<e for e in es)
            b,rem=divmod(c,a)
            if rem==0 and b.bit_count()<=w: vals.append(b)
        by[m]=vals
    exact={b for vals in by.values() for b in vals if b.bit_count()==w}
    for m,n in product(by,repeat=2):
        if m+n>mmax:continue
        for x,y in product(by[m],by[n]):
            if x.bit_count()+y.bit_count()!=w: continue
            lo=(a*x).bit_length()
            hi=max(lo,(x*x).bit_length(),(2*x*y).bit_length())
            for s in range(lo,hi+1):
                b=x+(y<<s)
                assert b.bit_count()==w and (a*b).bit_count()==m+n
                exact.add(b)
    for b in exact:terminal(a,b)
    return len(exact)
if __name__=='__main__':
    out=dict(product_two=double(),product_three=triple(),classified_pairs=small_squares())
    out['fixed_multipliers']={a:fixed(a) for a in E3+E4}
    out['binomial_specializations']=sum(x[1] for x in binary.check())
    print(json.dumps(out))
