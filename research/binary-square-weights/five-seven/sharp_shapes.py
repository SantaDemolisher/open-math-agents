"""Verify the finite shape list independently of Freiman's 3k−4 theorem."""
from itertools import combinations
from sharp_shape_arrangement import classify

def sum_count(s):return len({a+b for a in s for b in s})

def shapes():
    prefixes=classify(6,14)
    seven=set()
    for _,s in prefixes:
        for x in range(s[-1]+1,2*s[-1]+1):
            t=s+(x,)
            if sum_count(t)<=16:
                seven.add(min(t,tuple(x-a for a in reversed(t))))
    proposed={s for s in combinations(range(10),7) if s[0]==0 and sum_count(s)<=16
              and s<=tuple(s[-1]-x for x in reversed(s))}
    assert seven==proposed
    return sorted(seven)
if __name__=='__main__':
    print('Verified normalized seven-point shapes',shapes())
