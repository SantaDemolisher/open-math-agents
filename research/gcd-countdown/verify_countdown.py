"""Independently verify the A261309 orbit to its specified exclusive bound with exact integer arithmetic."""
import json
from math import gcd, prod
from pathlib import Path

LIMIT = 10 ** 30


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(path, limit=LIMIT):
    data = json.loads(path.read_text())
    require(data['exclusive_limit']==limit,'wrong endpoint')
    known = {2}

    def factorization(fs, n):
        require(len({p for p,_ in fs})==len(fs),'duplicated factor')
        require(all(p in known and e>0 for p,e in fs),'unproved prime or invalid multiplicity')
        require(prod(p**e for p,e in fs)==n,'incomplete factorization')

    # Lucas primality criterion. The gcd conditions force the order of g modulo
    # every prime divisor of p to be exactly p-1, forcing that divisor to be p.
    for p, (g,fs) in sorted((int(k),v) for k,v in data['prime_certificates'].items()):
        require(p>=3 and 0<g<p,'invalid primality witness')
        factorization(fs,p-1)
        require(pow(g,p-1,p)==1,'failed Fermat identity')
        require(all(gcd(pow(g,(p-1)//r,p)-1,p)==1 for r,_ in fs),'failed order identity')
        known.add(p)

    # a(1)=1 and a(2)=0 follow directly from the recurrence.
    n = 2
    v = 0
    count = 0
    zeros = []
    while n<limit:
        if v==0:
            zeros.append(n)
            if n>2:
                require(9*n+8 in known,'unproved reset primality')
            n,v=n+1,9*n+8
            continue
        D=9*(n+v)+8
        factors=data['factors'][count]
        count += 1
        factorization(factors,D)
        # The countdown argument x visits v,v-1,... while gcd(x,D)=1.
        # For each p|D the largest visited candidate divisible by p is floor(v/p)*p.
        w=max(v//p*p for p,_ in factors)
        if w==0:
            n,v=n+v,0
        else:
            g=gcd(w,D)
            require(1<g<=w,'invalid collision')
            n,v=n+v-w+1,w-g

    require(count==len(data['factors']),'unused trace rows')
    require(zeros==data['zeros'],'wrong list of zeros')
    return len(zeros),zeros[-1],count,len(known)-1


if __name__=='__main__':
    import sys
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('A261309-certificate.json')
    limit=int(sys.argv[2]) if len(sys.argv)>2 else json.loads(p.read_text())['exclusive_limit']
    print('Reached exclusive index',limit, 'with (number of zeros, largest zero, positive jumps, prime proofs)',verify(p,limit))
