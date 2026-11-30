import json
"""Exhaust the normalized weight-14 templates (2^h+1,B), 1 <= h <= 32.
The accompanying proof reduces all h >= 1 to this finite check.
"""
from itertools import combinations
from collections import defaultdict
def blocks(a,h,m):
    limit=24+(m-1)*(h+1)
    p=[1<<i for i in range(limit+1)]
    by=defaultdict(list)
    for i,j in combinations(range(1,limit+1),2):
        by[(p[i]+p[j])%a].append((i,j))
    if m==2:
        indices=((i,) for i in range(1,limit+1) if p[i]%a==a-1)
    elif m==3:
        indices=by.get(a-1,[])
    elif m==4:
        indices=((i,j,k) for i in range(1,limit+1) for j,k in by.get((-1-p[i])%a,[]) if i<j)
    elif m==5:
        indices=((i,j,k,l) for r,v in by.items() for i,j in v for k,l in by.get((-1-r)%a,[]) if j<k)
    else:
        indices=((i,j,k,l,u) for i,j,k in combinations(range(1,limit+1),3) for l,u in by.get((-1-p[i]-p[j]-p[k])%a,[]) if k<l)
    out=[]
    for exps in indices:
        num=1+sum(p[i] for i in exps)
        b,r=divmod(num,a)
        assert r==0 and num.bit_count()==m
        if b.bit_count()<=12: out.append(b)
    return sorted(set(out))
def check():
    allcounts=[]
    for h in range(1,33):
        a=(1<<h)+1
        top=14-6-(a*a).bit_count()
        bs={m:blocks(a,h,m) for m in range(2,top+1)}
        exact=set()
        for group in bs.values():
            exact.update(b for b in group if b.bit_count()==12)
        split=0
        for m,n in [(i,j) for i in bs for j in bs if i+j<=top]:
            for x in bs[m]:
                for y in bs[n]:
                    if x.bit_count()+y.bit_count()!=12: continue
                    lo=(a*x).bit_length()
                    hi=max(lo,(x*x).bit_length(),(2*x*y).bit_length())
                    for s in range(lo,hi+1):
                        b=x+(y<<s)
                        assert b.bit_count()==12 and (a*b).bit_count()==m+n
                        exact.add(b)
                        split+=1
        if top==6:
            for x in bs[2]:
                for y in bs[2]:
                    for z in bs[2]:
                        if x.bit_count()+y.bit_count()+z.bit_count()!=12: continue
                        big=max(q.bit_length() for q in [x*x,2*x*y,y*y,2*x*z,2*y*z,z*z,a*x,a*y])+3
                        for s in range((a*x).bit_length(),2*big+1):
                            for d in range((a*y).bit_length(),2*big+1):
                                b=x+(y<<s)+(z<<(s+d))
                                assert b.bit_count()==12 and (a*b).bit_count()==6
                                exact.add(b)
        wins=[b for b in exact if (a*a).bit_count()+(a*b).bit_count()+(b*b).bit_count()==14]
        if wins: raise AssertionError((a,wins))
        allcounts.append([h,len(exact),split])
    return allcounts
if __name__=='__main__':
    counts=check()
    print(json.dumps(dict(columns=['h','distinct_checked','split_checks'],rows=counts,total=sum(r[1] for r in counts))))
