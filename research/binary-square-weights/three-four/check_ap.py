"""Exact displacement checks for four-bit endpoints and nonsimple partners of three-bit endpoints."""
from itertools import product

def w(x): return x.bit_count()

def inverse_pair(a, limit=10):
    t = 1
    while pow(a,-1,1<<t).bit_count()<=limit:
        x,rem=divmod((1<<t)+1,a)
        if rem==0 and w(x)<=limit:
            yield x
        t+=1

def left_pairs(square):
    if square==4:
        roots=[13,15,47,111]
    elif square==3:
        roots=[7,23]+[1+(1<<e) for e in range(2,10)]
    else:
        roots=[3]
    return [(a,b) for a in roots for b in inverse_pair(a) if square!=3 or b!=1 or a in (7,23)]

def slots(x,y):
    lo=-x.bit_length()
    hi=y.bit_length()
    return [(None if e==lo else e,None if e==hi else e,w((x<<max(e,0))+(y<<max(-e,0)))) for e in range(lo,hi+1)]

def mid(a,b,c,d,target):
    groups=[slots(b*b,a*c),slots(a*d,b*c),slots(c*c,b*d)]
    minima=[min(row[2] for row in group) for group in groups]
    slack=target-sum(minima)
    if slack<0:return
    viable=[[row for row in group if row[2]<=least+slack] for group,least in zip(groups,minima)]
    for triple in product(*viable):
        if sum(row[2] for row in triple)!=target:continue
        if all(row[0]!=None for row in triple) and sum(row[0] for row in triple)>-2:continue
        if all(row[1]!=None for row in triple) and sum(row[1] for row in triple)<-2:continue
        return triple

if __name__=='__main__':
    for left,right in ((4,2),(3,3)):
        tested=0
        for (a,b),(d,c) in product(left_pairs(left),left_pairs(right)):
            if sum(map(w,[a,b,c,d]))!=14:continue
            tested+=1
            result=mid(a,b,c,d,14-left-right-4)
            assert result is None, (a,b,c,d,result)
        print('square weights',left,right,'input-filter survivors',tested)

    tested=0
    for d,c in left_pairs(3):
        if 3+w(d)+w(c)!=14:continue
        for h in range(2,1+max((c+1).bit_length(),(c+d).bit_length())):
            a=1+(1<<h)
            tested+=1
            assert mid(a,1,c,d,4) is None, (a,1,c,d)
    print('free binomial three-bit root, input-filter survivors',tested)

def sparse_pair(a,count,limit=10):
    def rec(n,start,left):
        if not left:
            b,r=divmod(n,a)
            if not r and w(b)<=limit: yield b
            return
        if n%a==0:return
        e=start
        while ((n*pow(a,-1,1<<e))% (1<<e)).bit_count()<=limit:
            yield from rec(n+(1<<e),e+1,left-1)
            e+=1
    yield from rec(1,1,count-1)

if __name__=='__main__':
    for wl,wr in ((2,2),(2,3),(3,2)):
        tested=0
        for b in sparse_pair(3,wl):
            for d in [7,23]+[1+(1<<e) for e in range(2,11)]:
                for c in sparse_pair(d,wr):
                    if sum(map(w,(3,b,c,d)))!=14:continue
                    tested+=1
                    assert mid(3,b,c,d,14-5-wl-wr) is None,(3,b,c,d)
        print('3-bit/2-bit endpoint square case, product weights',wl,wr,'tuples',tested)
        if wr==2:
            for b in sparse_pair(3,wl):
                if w(b)!=9:continue
                for h in range(2,1+max((3+b).bit_length(),(1+b).bit_length())):
                    assert mid(3,b,1,1+(1<<h),14-5-wl-wr) is None
    for wl,wr in ((2,2),(2,3),(2,4),(3,3)):
        tested=0
        for b,c in product(sparse_pair(3,wl),sparse_pair(3,wr)):
            if w(b)+w(c)!=10:continue
            tested+=1
            assert mid(3,b,c,3,14-4-wl-wr) is None,(3,b,c,3)
        print('both endpoint roots three, product weights',wl,wr,'tuples',tested)
    tested=0
    two=list(sparse_pair(3,2))
    for b,x,y in product(two,repeat=3):
        if w(b)+w(x)+w(y)!=10:continue
        for j in range((3*x).bit_length(),max((b*b+3*x).bit_length(),(9+b*x).bit_length())):
            c=x+(y<<j)
            assert mid(3,b,c,3,4) is None,(3,b,c,3)
            tested+=1
    print('split four-bit product, integer shifts checked',tested)
