"""Exact gain-curvature check at W-w=2m, with s old bits, 4<=s<=11."""
from fractions import Fraction
from functools import lru_cache
from math import comb
import json
import four_bit_curvature as old

U=1<<192
LIFT=U//old.U
def ceildiv(a,b):return -((-a)//b)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    vs=[t*s for t in x for s in y]
    return min(vs)//U,ceildiv(max(vs),U)
def scale(x,k):return (k*x[0],k*x[1]) if k>=0 else (k*x[1],k*x[0])
def div(x,y):
    assert x[0]>=0 and y[0]>0
    return x[0]*U//y[1],ceildiv(x[1]*U,y[0])
def square(x):
    l,r=x
    return (0 if l<=0<=r else min(l*l,r*r)//U,ceildiv(max(l*l,r*r),U))

@lru_cache(maxsize=None)
def gridlog(i):
    assert 1024<=i<=2048
    return scale(old.log_series(Fraction(i,1024)),LIFT)
def logpoint(x):
    assert x>0
    b=x.bit_length()-1
    j=(x*1024)>>b
    unit=gridlog(j)[0],gridlog(j+1)[1]
    return add(unit,scale(old.LOG2,(b-192)*LIFT))
def logratio(x,y):
    return max(0,logpoint(x[0])[0]-logpoint(y[1])[1]),logpoint(x[1])[1]-logpoint(y[0])[0]

@lru_cache(maxsize=None)
def atoms(s,l,r):
    p=(l,r);q=(U-r,U-l)
    pp=[(U,U)];qq=[(U,U)]
    for _ in range(s+1):
        pp.append(mul(pp[-1],p));qq.append(mul(qq[-1],q))
    def term(i,j):return mul(pp[i],qq[j])
    out=[]
    for i in range(s+2):
        j=s+1-i
        d2=(0,0)
        if i>=2:d2=add(d2,scale(term(i-2,j),i*(i-1)))
        if j>=2:d2=add(d2,scale(term(i,j-2),j*(j-1)))
        if i*j:d2=add(d2,scale(term(i-1,j-1),-2*i*j))
        out.append((term(i,j),d2))
    return out,mul(p,q)

def pair(s,l,r,A,B):
    if not A or not B:return (0,0)
    base,t=atoms(s,l,r)
    def group(forms):
        m=d2=k=(0,0)
        for i,c in forms:
            a,a2=base[i]
            m=add(m,scale(a,c));d2=add(d2,scale(a2,c));k=add(k,scale(a,c*i))
        kmin=min(i for i,c in forms);kmax=max(i for i,c in forms)
        if kmin==kmax:return m,d2,(kmin*U,kmax*U)
        lk,hk=div(k,m)
        return m,d2,(max(lk,kmin*U),min(hk,kmax*U))
    a,a2,ka=group(A);b,b2,kb=group(B);ab=add(a,b)
    logterms=add(mul(a2,logratio(ab,a)),mul(b2,logratio(ab,b)))
    return add(neg(mul(t,logterms)),mul(div(mul(a,b),mul(t,ab)),square(sub(ka,kb))))

def main():
    records=[]
    for s in range(4,12):
        for c in range(1,s+1):
            for d in range(s-c+1):
                e=comb(c,2)
                def keep(*xs):return tuple((k,v) for k,v in xs if v)
                pairs=[(((1,1),),keep((s-1,d),(s-2,e))),(((2,c),),((s-1,c),)),
                       (keep((2,d),(3,e)),((s,1),))]
                work=[(U//4096,U//2)];leaves=0;worst=None
                while work:
                    l,r=work.pop()
                    val=-U+sum(pair(s,l,r,A,B)[1] for A,B in pairs)
                    if val<0:
                        leaves+=1; worst=val if worst is None else max(val,worst)
                    else:
                        m=(l+r)//2
                        assert l<m<r,(s,c,d,l,r,val)
                        work.extend([(l,m),(m,r)])
                records.append([s,c,d,leaves,worst])
    print(json.dumps({'old_bits':[4,11],'bias':['1/4096','1/2'],'scale':U,'cases':len(records),
          'leaves':sum(row[-2] for row in records),'largest_t_gain_upper':max(row[-1] for row in records),
          'rows_s_c_d_leaves_upper':records},indent=2))

if __name__=='__main__':main()
