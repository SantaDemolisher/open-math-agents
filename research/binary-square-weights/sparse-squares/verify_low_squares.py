"""Compare the unrestricted run-length regions to the explicit sparse-square families."""
from pathlib import Path
import json,itertools
import two_run_polyhedra as isl
base=Path(__file__).resolve().parent
squares={1:[1],2:[3],3:[7,23],4:[13,15,47,111],5:[29,31,51,79,91,95,157,223,279,479,727,1471,5793]}
def blocks(n):
    return [len(list(g)) for _,g in itertools.groupby(bin(n)[2:][::-1])]
def verify(r):
    data=json.loads((base/f'low-{r}-5.json').read_text());names=[f'x{i}' for i in range(2*r-1)]
    def parse(cond):
        p=isl.read(isl.ctx,('{['+','.join(names)+']:'+cond+'}').encode());assert p;return p
    for w in range(1,6):
        conditions=[]
        for n in squares[w]:
            assert (n*n).bit_count()==w
            widths=blocks(n)
            if len(widths)==len(names):conditions.append(' and '.join(s+'='+str(v) for s,v in zip(names,widths)))
        if r==2 and w==3:conditions+=['x0=1 and x2=1 and x1>=1']
        if r==2 and w==5:conditions+=['x0=2 and x2=1 and x1>=1','x0=1 and x2=2 and x1>=2']
        if r==3 and w==5:conditions+=['x0=1 and x2=1 and x4=1 and x3=x1-1 and x1>=2']
        expected=parse(' or '.join('('+s+')' for s in conditions) or '1=0')
        actual=parse('1=0')
        for row in data['cells'][w]:actual=isl.union(actual,isl.read(isl.ctx,row.encode()))
        for a,b in [(expected,actual),(actual,expected)]:
            difference=isl.sub(isl.copy(a),isl.copy(b))
            if isl.empty(difference)!=1:raise RuntimeError(r,w,isl.to_str(difference).decode())
            isl.free(difference)
        isl.free(expected);isl.free(actual)
    print(f'{r} runs: exact set equality for each square weight 1, 2, 3, 4 and 5.',flush=True)
if __name__=='__main__':
    import sys
    for r in range(1,int(sys.argv[1])+1):verify(r)
