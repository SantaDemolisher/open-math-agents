"""Three positions, both endpoints from the fixed sparse-square lists."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json
from heavy import quotients, test, w

SPARSE = [3,7,23,13,15,47,111,29,31,51,79,91,95,157,223,279,479,727,1471,5793]
@lru_cache(None)
def one_block(a,weight,m):
    if m<=3:return quotients(a,weight,m)
    assert m==4
    span=a.bit_length()*(weight+m-1)
    vals=[]
    for i,j,k in combinations(range(1,span+1),3):
        n=1+(1<<i)+(1<<j)+(1<<k)
        if n%a==0 and w(n//a)==weight: vals.append(n//a)
    return vals

def split_pairs(a,wb):
    for wx in range(1,wb):
        for x in quotients(a,wx,2):
            for y in quotients(a,wb-wx,2):
                yield x,y

def stable_at(a,c,x,y):
    # The square terms at 0,j,2j must have gaps wider than AC, with one
    # additional place for a carry. The two products AB and CB also stabilize.
    return max((a*x).bit_length(),(c*x).bit_length(),
               (a*c).bit_length()+3+max((x*x).bit_length(),(2*x*y).bit_length(),(y*y).bit_length()))

def fixed_ends():
    counts=Counter()
    for a in SPARSE:
        for c in SPARSE:
            wb=14-w(a)-w(c)
            if wb<2:continue
            total=14-w(a*a)-w(c*c)-1
            for m in range(2,total//2+1):
                for b in one_block(a,wb,m):
                    test(a,b,c);counts['direct']+=1
                if m!=4:continue
                for x,y in split_pairs(a,wb):
                    for j in range((a*x).bit_length(),stable_at(a,c,x,y)+1):
                        b=x+(y<<j)
                        test(a,b,c);counts['two_blocks']+=1
    return counts

if __name__=='__main__':print(json.dumps(fixed_ends()))
