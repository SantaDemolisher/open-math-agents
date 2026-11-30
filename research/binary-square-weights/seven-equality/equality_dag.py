"""Generate a compact collision DAG for increasing seven-point supports with ≤17 sums."""
from functools import cache
from itertools import combinations,combinations_with_replacement
from sharp_shape_arrangement import reduce_row,add_row,primitive,possible
sl=[(0,)*6]+[tuple(int(i==j) for j in range(6)) for i in range(6)]
pairs=list(combinations_with_replacement(range(7),2))
rows=[tuple(x+y for x,y in zip(sl[i],sl[j])) for i,j in pairs]
feasible=cache(possible)
@cache
def walk(basis):
    cls={}
    for n,row in enumerate(rows):cls.setdefault(reduce_row(row,basis),n)
    singles=list(cls.values())
    if len(singles)<=17:
        assert len(basis)==5
        norm=[reduce_row(x,basis) for x in sl]
        col=next(i for i in range(6) if any(w[i] for w in norm))
        return ('ray',primitive([w[col] for w in norm],True))
    links={}
    for i,j in combinations(singles,2):
        a,b=pairs[i];c,d=pairs[j]
        if (a<=c and b<=d) or (a>=c and b>=d):continue
        eq=tuple(x-y for x,y in zip(rows[i],rows[j]))
        child=add_row(basis,eq)
        if feasible(child,6):links[i,j]=child
    # Remove representatives with the most feasible coincidences first.
    while len(singles)>18:
        def score(k):
            remaining={b for (i,j),b in links.items() if i!=k and j!=k}
            return (len(remaining),sum(k!=i and k!=j for (i,j) in links),k)
        k=min(singles,key=score)
        singles.remove(k)
        links={p:c for p,c in links.items() if k not in p}
    for child in set(links.values()):walk(child)
    return ('split',singles,links)
if __name__=='__main__':
    walk(())
    seen=set();rays=[]
    def trace(b):
        if b in seen:return
        seen.add(b);n=walk(b)
        if n[0]=='ray':rays.append(n[1])
        else:
            for c in set(n[2].values()):trace(c)
    trace(())
    from collections import Counter
    print('States by rank',Counter(map(len,seen)),'rays',len(rays),'branches',sum(len(walk(b)[2]) for b in seen if walk(b)[0]=='split'))
