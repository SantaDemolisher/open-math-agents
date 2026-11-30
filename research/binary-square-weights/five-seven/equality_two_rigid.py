"""Check uniqueness of the coefficient profile for the two sparse equality shapes."""
from itertools import combinations
from equality_four import EXAMPLES, residual, square_weight
from seven_standard import make_slots

def verify():
    cases={
        (0,1,2,3,4,6,8):((3,12),(0,0,-1,-2,-3,-5,-7),{0,1,3,5,6},{3:[(1,0,3),(2,1,2)],12:[(2,4,6),(1,5,5)]}),
        (0,1,2,3,5,6,8):((4,),(0,0,-1,-1,-2,-3,-4),{0,1,4,5,6},{4:[(4,1,3),(1,2,2)]})}
    for S,(expect,v,forced,terms) in cases.items():
        slots=make_slots(S);multi=[d for d in sorted(slots) if len(slots[d])>1]
        good={E:laws for E in combinations(multi,17-len(slots)) if (laws:=residual(S,E))}
        assert good=={expect:{('fixed',v)}} and len(multi)>len(expect)
        assert {i for d,p in slots.items() if len(p)==1 and d not in expect for i in p[0][:2]}==forced
        for d,desired in terms.items():
            exps=[v[i]+v[j]+int(i!=j) for i,j,_ in slots[d]]
            assert [(1<<(e-min(exps)),i,j) for e,(i,j,_) in zip(exps,slots[d])]==desired
        A=EXAMPLES[S];bits=tuple(a.bit_length()-1 for a in A)
        assert all(a==1<<b for a,b in zip(A,bits)) and tuple(b-i for i,b in zip(S,bits))==v
        assert square_weight(S,A)==17
    print('Verified both sparse equality templates have one relative valuation law each.')
if __name__=='__main__':verify()
