"""Rule out all mixed slots of weight two at the equal odd endpoints 3."""
from math import isqrt
from collections import Counter

def classify():
    near,far=Counter(),Counter()
    for i in range(4):
        # When i=0 first square slot has valuation 1; otherwise valuation 0.
        first = 2 if i==0 else 1
        for r in range(59):
            n = first+(1<<r)-9
            if n<=0 or n%(1<<i):continue
            q=n>>i;b=isqrt(q)
            if b*b==q and b%2:near[b.bit_count()]+=1
    for k in range(1,115):
        for d in range(4,56):
            q=1+((1<<d)-9)*(1<<k)
            b=isqrt(q)
            if b*b==q:far[b.bit_count()]+=1
    assert 10 not in near and 10 not in far
    return dict(near),dict(far)

if __name__=='__main__':print(classify())
