"""Independent raw-shape enumeration, canonicalization, and comparison."""
import argparse
import pathlib
import re
import subprocess
import tempfile

root=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('N',type=int,choices=range(27,45),nargs='?')
arg=p.parse_args()

def points(text):
    return [tuple(map(int,p)) for p in re.findall(r'\((-?\d+),(-?\d+)\)',text)]

def canonical(vertices):
    images=[]
    for sign in (-1,1):
        z=[(x,sign*y) for x,y in vertices]
        for turn in range(4):
            x0=min(x for x,y in z)
            y0=min(y for x,y in z)
            images.append(tuple(sorted((x-x0,y-y0) for x,y in z)))
            z=[(-y,x) for x,y in z]
    return min(images)

with tempfile.TemporaryDirectory() as tmp:
    exe=str(pathlib.Path(tmp)/'second_search')
    subprocess.run(['c++','-std=c++17','-O3',str(root/'second_search.cpp'),'-o',exe],check=True)
    for n in ([arg.N] if arg.N else range(27,45)):
        k=len(points((root/'certificates'/f'{n}.txt').read_text()))
        text=subprocess.check_output([exe,str(n),str(k-1)],text=True)
        got={canonical(points(row)) for row in text.splitlines() if row.startswith('form ')}
        expected={tuple(points(row)) for row in (root/'forms'/f'{n}.txt').read_text().splitlines()}
        if not got or got!=expected:raise ValueError(f'classification mismatch at {n}')
        print(n,k,len(got),'canonical classes verified',flush=True)
