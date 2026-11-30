"""Check the four representative valuation laws and expressions in the AP equality proof."""
from fractions import Fraction as F
from itertools import combinations
from equality_four import residual
from seven_standard import make_slots
S=tuple(range(7))
FIXED={
 (2,4,7):((0,0,-3,-3,-5,-6,-8),{2:'1U 4',3:'1V 1U',4:'4Z 16BV 1UU',8:'1U 4VR 1ZZ',9:'1V 1ZR',10:'1Z 1RR'}),
 (3,4,5):((0,0,-1,0,-1,-1,-2),{2:'1U 1BB',4:'4Z 8BV 1UU',7:'1B 1UR 2VZ',8:'1U 4VR 1ZZ'}),
 (5,6,7):((0,0,-1,-1,-3,-4,-6),{5:'1R 2BZ 4UV',7:'1B 2UR 4VZ'})}
# B and R are the odd parts at indices 1 and 5. They are both one after
# the exterior step; omitting a B/R in an intermediate display means they
# were already set to one there.
def verify():
    p=make_slots(S);active=sorted(d for d,a in p.items() if len(a)>1)
    allL={E:l for n in range(4) for E in combinations(active,n) if (l:=residual(S,E))}
    trip=set(FIXED)|{(3,4,9)}
    assert set(allL)==trip|{tuple(12-d for d in reversed(E)) for E in trip}
    labels=['','B','U','V','Z','R','']
    def mon(i,j):return labels[i]+labels[j]
    for E,(v,tests) in FIXED.items():
        assert allL[E]=={('fixed',v)}
        for d,line in tests.items():
            terms=p[d];es=[v[i]+v[j]+(i!=j) for i,j,_ in terms]
            got=' '.join(str(1<<(e-min(es)))+mon(i,j) for e,(i,j,_) in zip(es,terms))
            # Keep both boundary factors in the two exact pre-exterior formulas.
            if d==4 or (E==(5,6,7) and d in (5,7)):assert got==line
            else:assert got.replace('B','').replace('R','')==line.replace('B','').replace('R','')
    E=(3,4,9)
    v=((0,0),(0,0),(0,-1),(1,0),(0,-1),(0,-1),(0,-2))
    assert allL[E]=={('one',v,1,None,1,0)}
    tests={2:'0,0U 0,0BB',3:'1,1V 0,0BU',4:'0,2Z 1,3BV 0,0UU',5:'0,0R 0,0BZ 1,0UV',7:'0,0B 0,0UR 1,1VZ',8:'0,0U 1,2VR 0,0ZZ',10:'0,0Z 0,0RR'}
    for d,line in tests.items():
        terms=p[d];es=[(v[i][0]+v[j][0],v[i][1]+v[j][1]+(i!=j)) for i,j,_ in terms]
        m=min(es,key=lambda x:sum(x))
        assert all(a>=m[0] for a,b in es)
        got=' '.join(f'{a-m[0]},{b-m[1]}'+mon(i,j) for (a,b),(i,j,_) in zip(es,terms))
        assert got==line
    print('Verified seven exceptional triples, four representative laws, and all AP budget expressions.')
if __name__=='__main__':verify()
