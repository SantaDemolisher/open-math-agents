from math import isqrt
from check_ap import w,sparse_pair,left_pairs,mid

def one_bit_candidates(a,b,k):
    candidates=set()
    for x,y in ((a,b*b),(b,a)):
        for t in range(1,w(x)*k+w(y-1)+1):
            v,r=divmod((1<<t)-y,x)
            if v>0 and not r and w(v)==k:candidates.add(v)
    for t in range(1,k*(k+1)//2+w(b-1)+1):
        y=(1<<t)-b
        if y<=0:continue
        c=isqrt(y)
        if c*c==y and w(c)==k:candidates.add(c)
    return candidates

if __name__=='__main__':
    pairs={(3,b) for n in (2,3) for b in sparse_pair(3,n)} | set(left_pairs(3))
    checked=0
    for a,b in pairs:
        k=13-w(a)-w(b)
        if not 4<=k<=5:continue
        target=13-k-w(a*a)-w(a*b)
        if not 4<=target<=5:continue
        for c in one_bit_candidates(a,b,k):
            checked+=1
            assert mid(a,b,c,1,target) is None,(a,b,c)
    print('single heavy endpoint, inner C at least four bits:',checked,'one-bit candidates')

if __name__=='__main__':
    k=3
    pairs=set()
    for a in [3,7,23,13,15,47,111]+[1+(1<<h) for h in range(2,11)]:
        for n in range(2,7-w(a*a)):
            for b in sparse_pair(a,n):
                if w(a)+w(b)==10:pairs.add((a,b))
    twos=list(sparse_pair(3,2))
    for x in twos:
        for y in twos:
            if w(x)+w(y)!=8:continue
            for j in range((3*x).bit_length(),25):
                pairs.add((3,x+(y<<j)))
    tested=0
    for a,b in pairs:
        target=10-w(a*a)-w(a*b)
        if not 4<=target<=6:continue
        cs=one_bit_candidates(a,b,k)
        if target==6:
            gap=a.bit_length()+(b*b).bit_length()+3
            for s in range(1,gap+1):
                for d in range(1,gap+1):
                    cs.add(1+(1<<s)+(1<<(s+d)))
        for c in cs:
            tested+=1
            assert mid(a,b,c,1,target) is None,(a,b,c,target)
    print('three-bit C:',len(pairs),'outer pairs;',tested,'candidate checks')

def two_simple(k):
    # Used only for k=2 and k=1. Each equation has an exponent bound from
    # complementing the other odd summand in a block of binary ones.
    for wa in range(2,13-k):
        wb=13-k-wa
        mt=wa*k+wb*(wb+1)//2-1
        nt=wb*k+wa-1
        rt=k*(k+1)//2+wb-1
        cs=[1] if k==1 else [1+(1<<s) for s in range(1,max(nt,rt))]
        for c in cs:
            for r in range(1,rt+1):
                b=(1<<r)-c*c
                if b<1 or w(b)!=wb:continue
                for t in range(1,mt+1):
                    a,rem=divmod((1<<t)-b*b,c)
                    if a>1 and not rem and w(a)==wa:yield a,b,c
                for n in range(1,nt+1):
                    a=(1<<n)-b*c
                    if a>1 and w(a)==wa:yield a,b,c
            for n in range(1,nt+1):
                for t in range(1,mt+1):
                    disc=c**4-4*(c*(1<<n)-(1<<t))
                    if disc<0:continue
                    v=isqrt(disc)
                    if v*v!=disc:continue
                    for d in {v,-v}:
                        b,r=divmod(c*c+d,2)
                        a=(1<<n)-b*c
                        if not r and b>0 and a>1 and w(b)==wb and w(a)==wa:yield a,b,c

if __name__=='__main__':
    k=2
    double=set(two_simple(k))
    for a,b,c in double:
        assert mid(a,b,c,1,11-w(a*a)-w(a*b)) is None
    pairs=set()
    for a in [3,7,23,13,15,47,111]+[1+(1<<h) for h in range(2,11)]:
        for n in range(2,7-w(a*a)):
            for b in sparse_pair(a,n):
                if w(a)+w(b)==11:pairs.add((a,b))
    for x in twos:
        for y in twos:
            if w(x)+w(y)!=9:continue
            for j in range((3*x).bit_length(),60):
                pairs.add((3,x+(y<<j)))
    tested=0
    for a,b in pairs:
        target=11-w(a*a)-w(a*b)
        if not 5<=target<=7:continue
        cs=one_bit_candidates(a,b,k)
        if target>=6:
            gap=a.bit_length()+(b*b).bit_length()+4
            cs.update(1+(1<<s) for s in range(1,gap+1))
        for c in cs:
            tested+=1
            assert mid(a,b,c,1,target) is None,(a,b,c,target)
    print('two-bit C:',len(double),'two-simple candidates;',len(pairs),'outer pairs;',tested,'checks')

if __name__=='__main__':
    k=1
    fixed={3,7,23,13,15,47,111,29,31,51,79,91,95,157,223,279,479,727,1471,5793}
    double=set(two_simple(1))
    for a,b,c in double:
        assert mid(a,b,c,1,12-w(a*a)-w(a*b)) is None
    # In the S=7 case at least one mixed slot is simple.
    roots=set(fixed)
    for e in range(1,61):
        roots.add(1+(1<<e))
        roots.update(1+(1<<f)+(1<<e) for f in range(1,e))
    single=set()
    for a in roots:
        wa=w(a); wb=12-wa
        if wb<2 or w(a*a)>5:continue
        values={(1<<wb)-1}
        for t in range(1,wa+wb*(wb+1)//2):
            d=(1<<t)-a
            if d>0 and isqrt(d)**2==d:values.add(isqrt(d))
        for n in range(1,wb+wa):
            values.add((1<<n)-a)
        for b in values:
            if b>1 and w(b)==wb and w(a*a)+w(a*b)==7:
                single.add((a,b))
                assert mid(a,b,1,1,5) is None, (a,b)
    pairs=set()
    for a in [3,7,23,13,15,47,111]+[1+(1<<h) for h in range(2,11)]:
        for n in range(2,7-w(a*a)):
            for b in sparse_pair(a,n,limit=10):
                if w(a)+w(b)==12:pairs.add((a,b))
    for a,b in pairs:
        assert mid(a,b,1,1,12-w(a*a)-w(a*b)) is None, (a,b)
    print('one-bit C:',len(double),'two-simple tuples;',len(single),'one-simple tuples;',len(pairs),'bounded outer pairs')
