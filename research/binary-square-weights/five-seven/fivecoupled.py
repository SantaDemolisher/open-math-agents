from itertools import combinations, product
from collections import Counter
from pathlib import Path
import sympy as sy
def solve(row):
    e, a = row[:5], row[5:]
    target = [1+e.count(d) for d in range(9)]
    v = [0,0,*sy.symbols("x y z")]
    slots = [[] for _ in target]
    for i in range(5):
        for j in range(i,5):
            slots[i+j].append((a[i]*a[j],v[i]+v[j]+int(i!=j)))
    cons = []
    for d,slot in enumerate(slots):
        if len(slot)!=2: continue
        (A,p),(B,q) = slot
        if A.bit_count()+B.bit_count()==target[d]: continue
        feasible=[s for s in range(-A.bit_length()+1,B.bit_length()) if ((A<<max(s,0))+(B<<max(-s,0))).bit_count()==target[d]]
        cons.append((p-q,feasible))
    for equations in combinations(cons,3):
        mat,rhs=sy.linear_eq_to_matrix([f for f,_ in equations],v[2:])
        if not mat.det():continue
        inv=mat.inv()
        for shifts in product(*(values for _,values in equations)):
            sol=inv*(rhs+sy.Matrix(shifts))
            if any(x.q!=1 for x in sol):continue
            subs=dict(zip(v[2:],map(int,sol)))
            def wt(slot):
                terms=[(c,int(t.subs(subs)) if hasattr(t,'subs') else t) for c,t in slot]
                lo=min(t for c,t in terms)
                return sum(c<<(t-lo) for c,t in terms).bit_count()
            assert not all(wt(slot)==target[d] for d,slot in enumerate(slots)),(row,sol)
        return 'rank3'
if __name__=='__main__':
    here=Path(__file__).resolve().parent
    for file in ('five9-survive.txt','five9-extra-survive.txt'):
        rows=[list(map(int,line.split())) for line in (here/file).read_text().splitlines()]
        results=Counter()
        for r in rows:
            status=solve(r)
            if status=='residual':print('residual',r,flush=True)
            results[status]+=1
        assert results == {'rank3': 89 if file == 'five9-survive.txt' else 87}, results
        print(file,results,flush=True)
