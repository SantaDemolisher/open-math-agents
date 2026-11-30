"""Reproduce the sharp square-weight bounds at support sizes 4,5,6,8."""
from itertools import product
import pure_slots,profiles

examples = {
    4:(range(4),(1,1,2,2)),
    5:(range(5),(1,1,2,2,4)),
    6:(range(6),(1,1,2,2,2,2)),
    8:((0,1,2,3,4,5,8,9),(1,1,2,2,2,2,2,2)),
}

def square_weight(s,a):
    out={}
    for i,x in enumerate(a):
        for j,y in enumerate(a):
            d=s[i]+s[j];out[d]=out.get(d,0)+x*y
    return sum(x.bit_count() for x in out.values())

def exclude(rec,m,target,K):
    pure=set(d for d,slot in rec['slots'] if d not in rec['e'])
    forced={i for d,slot in rec['slots'] if d in pure and len(slot)==1 for i in slot[0][:2]}
    choices=[(1,) if i in forced else range(1,1<<K,2) for i in range(m)]
    for odd in product(*choices):
        cost=0
        for d,slot in rec['slots']:
            low=sum((odd[i]*odd[j])<<shift for i,j,shift in slot)
            bits=(low % (1<<K)).bit_count()+int(low >= (1<<K))
            if d in pure and bits>1:break
            cost+=max(bits,1+int(d not in pure))
            if cost>target:break
        else:raise RuntimeError(('unexcluded residue class',rec,odd))

def check(m):
    s,a=examples[m]
    minimum=square_weight(s,a)
    target=minimum-1
    data=pure_slots.search(m,target)
    count=0
    for row in data['survive']:
        for rec in profiles.profiles(row,m,3):
            exclude(rec,m,target,3);count+=1
    print(f"{m} occupied coefficients: minimum {minimum}, {data['shapes']} shapes, "
          f"{data['tested']} exception patterns, {count} valuation profiles; all excluded.",flush=True)

if __name__=='__main__':
    for m in examples:check(m)
