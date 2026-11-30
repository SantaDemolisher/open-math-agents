"""Complete collision search for dyadic seven-term arithmetic-progression coefficients."""
from itertools import combinations
from functools import cache
from collections import Counter
from fractions import Fraction as F
from seven_standard import UNIT,ZERO,make_slots,sub,instant,rewrite,equate
S=tuple(range(7));slots=list(make_slots(S).values());win=set();rational=set()
def carry(forms):
    bag=Counter(forms)
    while True:
        f=next((f for f,n in bag.items() if n>=2),None)
        if f is None:break
        n=bag[f]//2;bag[f]-=2*n;bag[(*f[:-1],f[-1]+1)]+=n
    return tuple(f for f,n in bag.items() if n)
@cache
def visit(images):
    free=[i for i in range(7) if any(r[i] for r in images[:7])]
    if not free and any(r[-1].denominator!=1 for r in images[:7]):return
    rows=[carry(rewrite(x,images) for i,j,x in p) for p in slots]
    n=sum(map(len,rows))
    if n<=17:
        (win if not free else rational).add((n,images))
    if not free:return
    options={sub(x,y) for row in rows for x,y in combinations(row,2) if not instant(sub(x,y))}
    # Slots consisting entirely of fixed differences can never change, except
    # for a common translation of their binary exponents.
    lo=0
    for row in rows:
        if any(not instant(sub(x,y)) for x,y in combinations(row,2)):lo+=1
        else:lo+=len(row)
    if lo>17:return
    for eq in options:
        new=equate(images,eq)
        if new is not None:visit(new)
def verify():
    visit(tuple(ZERO if i<2 else x for i,x in enumerate(UNIT)))
    fixed={(n,tuple(int(r[-1]) for r in im[:7])) for n,im in win}
    primary=(0,0,1,1,2,1,2)
    rev=primary[::-1]
    reflected=tuple(t-rev[0]-i*(rev[1]-rev[0]) for i,t in enumerate(rev))
    assert fixed=={(17,primary),(17,reflected)} and not rational
    assert visit.cache_info().currsize==6075
    print('Verified 6075 carry states; two attaining AP valuations, exchanged by reflection.')
if __name__=='__main__':verify()
