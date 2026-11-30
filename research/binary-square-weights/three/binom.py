"""All three-position templates with nontrivial endpoints, one of input weight two."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import json
from heavy import w, test, quotients
from fixed import SPARSE, one_block, split_pairs

@lru_cache(None)
def binom_product(wb,m):
    # Kaneko–Stoll 2.1 and 2.2, with endpoint input weight 2.
    assert wb>=3 and m in (2,3)
    cap=4*wb-4 if m==2 else 8*wb-13
    for_h=[]
    for es in combinations(range(1,cap),m-1):
        v=1+sum(1<<i for i in es)
        for h in range(2,es[-1]+1):
            a=(1<<h)+1
            if v%a==0 and w(v//a)==wb:
                for_h.append((a,v//a))
    return tuple(for_h)

def nonthree_binom():
    counts=Counter()
    for wc in range(2,10):
        wb=12-wc
        for m in (2,3):
            for a,b in binom_product(wb,m):
                if wc==2:
                    # For shifts beyond b's width, the two products have 2wb bits.
                    for h in range(2,b.bit_length()+1):
                        test(a,b,1+(1<<h));counts['two_binom']+=1
                for c in SPARSE:
                    if c!=3 and w(c)==wc:
                        test(a,b,c);counts['fixed_other']+=1
                if wc==3:
                    # An unlisted five-bit square is possible at input weight three.
                    for n in (2,3):
                        for c in quotients(b,wc,n):
                            if w(c*c)==5:test(a,b,c);counts['other_square_five']+=1
        # If the small product is on the opposite endpoint, enumerate it first.
        for c in SPARSE:
            if c==3 or w(c)!=wc: continue
            for n in (2,3):
                for b in quotients(c,wb,n):
                    for h in range(2,b.bit_length()+1):
                        test(1+(1<<h),b,c);counts['opposite_fixed_product']+=1
        # For a nonlisted weight-3 endpoint with a five-bit square, 3+5
        # square bits leave at most three bits in each outer product.
    return counts

def one_three():
    counts=Counter()
    for wc in range(2,11):
        wb=12-wc
        # Directly generate both sparse outer products for the case C²>=5.
        for m in (2,3):
            for b in quotients(3,wb,m):
                for n in (2,3):
                    for c in quotients(b,wc,n):
                        test(3,b,c);counts['two_sparse_products']+=1
                if wc==2:
                    for h in range(2,b.bit_length()+1):
                        test(3,b,1+(1<<h));counts['bounded_middle']+=1
        if wc==2:
            for n in (2,3):
                for c,b in binom_product(wb,n):
                    test(3,b,c);counts['bounded_binom_product']+=1
        # Any missed five-bit-square case has a simple middle. The only
        # case with C binomial and both products of weight >=4 also has a simple middle.
        # B²+3C=2^t, hence t=w(3C)+w(B²-1)≤2wc+wb(wb+1)/2-1.
        tmax=2*wc+wb*(wb+1)//2-1
        bs=set()
        for m in (2,3,4):
            bs.update(one_block(3,wb,m))
        for x,y in split_pairs(3,wb):
            for j in range((3*x).bit_length(),tmax//2+1):
                bs.add(x+(y<<j))
        for b in bs:
            for t in range(1,tmax+1):
                z=(1<<t)-b*b
                if z>0 and z%3==0 and w(z//3)==wc:
                    test(3,b,z//3);counts['power_middle']+=1
    return counts
if __name__=='__main__':
    print(json.dumps({'binomial':nonthree_binom(),'three':one_three()},sort_keys=True))
