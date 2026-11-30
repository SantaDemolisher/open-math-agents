"""Check the equal-weight-14 ternary progression with a pure endpoint."""
from itertools import combinations
from check_ap import slots,sparse_pair

def check(b,c):
    w=int.bit_count
    if w(b)+w(c)!=13:return
    needed=w(c)-w(b*c)-w(c*c)
    assert all(weight!=needed for lo,hi,weight in slots(b*b,c)), (b,c,needed)

counts={}
def cases(name, pairs):
    n=0
    for b,c in set(pairs):
        if b>1 and c>1 and b.bit_count()+c.bit_count()==13:
            check(b,c)
            n+=1
    counts[name]=n

def one_mixed():
    for k in range(8,12):
        wb=13-k
        for t in range(1,k+wb*(wb+1)//2):
            for b in range(3,1<<((t+1)//2),2):
                c=(1<<t)-b*b
                if c>0 and b.bit_count()==wb and c.bit_count()==k:
                    yield b,c

def two_product():
    # Kaneko-Stoll Theorem 2.1 gives BC<2^(2*3*10-4) in this case.
    for t in range(2,56):
        for h,j in combinations(range(1,t),2):
            b=1+(1<<h)+(1<<j)
            c,r=divmod((1<<t)+1,b)
            if not r and c.bit_count()==10:yield b,c

if __name__=='__main__':
    cases('one mixed bit',one_mixed())
    cases('published five-bit square exceptions',
        ((b,c) for c in (479,1471) for n in (2,3) for b in sparse_pair(c,n)))
    cases('three-bit times ten-bit, two-bit product',two_product())
    cases('two-bit times eleven-bit, products of at most three bits',
        ((b,c) for h in range(1,12) for b in [1+(1<<h)]
         for n in (2,3) for c in sparse_pair(b,n,limit=11)))
    print(counts)
