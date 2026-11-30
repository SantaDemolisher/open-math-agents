"""Check the nine valuation families and every slot used in the one-hole proof."""
from itertools import combinations
from fractions import Fraction as F
from equality_four import residual, square_weight, EXAMPLES
from seven_standard import make_slots
S=(0,1,2,3,4,5,7)
FIXED={
 (2,5,7):((0,0,2,2,2,3,3),{5:'2 1 4UV'}),
 (2,5,8):((0,0,0,0,-1,0,-1),{8:'4 8V 1'}),
 (2,5,10):((0,0,1,1,2,1,2),{2:'4U 1',10:'4V 1',6:'1 4U 1VV'}),
 (3,4,6):((0,0,-1,-3,-3,-4,-6),{8:'2 1V 1',10:'1V 1',2:'1U 1',5:'1 2 1UV'}),
 (4,7,8):((0,0,-1,-1,-2,-1,-2),{4:'2 4V 1UU'}),
 (5,6,8):((0,0,-1,-1,-3,-2,-4),{4:'1 4V 1UU'})}
# The variable in each row is called k in the accompanying proof.
PARAM={
 (2,3,6):(2,((0,0),(0,0),(-2,1),(-3,0),(-4,1),(-5,1),(-7,1)),{3:'0,0V 1,1U',8:'1,0 0,0V 0,0',10:'0,0V 0,0'}),
 (2,3,8):(2,((0,0),(0,0),(-2,0),(-3,0),(-4,-1),(-5,0),(-7,-1)),{4:'0,0 1,1V 0,0UU'}),
 (3,6,10):(4,((0,0),(0,0),(0,-1),(-1,0),(-1,0),(-1,-1),(-2,0)),{7:'0,0 1,-2U 0,0V',8:'0,1 0,0V 0,0'})}
def verify():
    slots=make_slots(S)
    active=sorted(d for d,p in slots.items() if len(p)>1)
    actual={E:laws for n in range(4) for E in combinations(active,n) if (laws:=residual(S,E))}
    assert set(actual)==set(FIXED)|set(PARAM) and len(slots)==14
    labels=('','','U','V','','','')
    for E,options in actual.items():
        assert {i for d,p in slots.items() if len(p)==1 and d not in E for i in p[0][:2]}=={0,1,4,5,6}
        if E in FIXED:
            v,checks=FIXED[E];assert options=={('fixed',v)}
            for d,line in checks.items():
                p=slots[d];ex=[v[i]+v[j]+int(i!=j) for i,j,_ in p]
                assert ' '.join(str(1<<(e-min(ex)))+labels[i]+labels[j] for e,(i,j,_) in zip(ex,p))==line
        else:
            kmin,v,checks=PARAM[E];s,t=v[-1]
            law=tuple((F(a,s),F(b)-F(a*t,s)) for a,b in v)
            assert options=={('one',law,None,s*kmin+t,abs(s),t%abs(s))}
            for d,line in checks.items():
                p=slots[d];ex=[(v[i][0]+v[j][0],v[i][1]+v[j][1]+int(i!=j)) for i,j,_ in p]
                m=min(ex,key=lambda ab:ab[0]*kmin+ab[1])
                assert all(a>=m[0] for a,b in ex)
                assert ' '.join(f'{a-m[0]},{b-m[1]}'+labels[i]+labels[j] for (a,b),(i,j,_) in zip(ex,p))==line
    A=EXAMPLES[S]
    assert tuple(a.bit_length()-1-i for i,a in zip(S,A))==FIXED[3,4,6][0]
    assert square_weight(S,A)==17
    print('Verified 9 one-hole valuation families, all used coefficient expressions, and the rigid attaining template.')
if __name__=='__main__':verify()
