"""All three-run odd equal-weight squares at each specified binary weight."""
import argparse
import json
from pathlib import Path

def classify(k):
    if k<3:return (0,0,None)
    greatest=0;count=0;params=None
    def record(n,widths,starts):
        nonlocal greatest,count,params
        if (n*n).bit_count()!=k:return
        count+=1
        if n>greatest:greatest=n;params=(*widths,*starts)
    for a in range(1,k-1):
        for b in range(1,k-a):
            c=k-a-b
            A,B,C=(2**j-1 for j in (a,b,c))
            # Six positive square terms, including their factors of two.
            L=max(z.bit_length() for z in (A*A,2*A*B,2*A*C,B*B,2*B*C,C*C))
            for p in range(a+1,L+1):
                x=A+(B<<p)
                stop=max((x*x).bit_length(),(2*x*C).bit_length())
                for h in range(p+b+1,stop):
                    record(x+(C<<h),(a,b,c),(p,h))
            for g in range(b+1,L+1):
                y=B+(C<<g)
                stop=max((A*A).bit_length(),(2*A*y).bit_length())
                for p in range(max(a+1,L+1),stop):
                    record(A+(y<<p),(a,b,c),(p,p+g))
    return count,greatest,params

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('last',type=int)
    parser.add_argument('--first',type=int,default=3)
    args=parser.parse_args()
    for k in range(args.first,args.last+1):
        count,n,parameters=classify(k)
        print(json.dumps(dict(k=k,count=count,maximum=n,length=n.bit_length(),parameters=parameters)),flush=True)
