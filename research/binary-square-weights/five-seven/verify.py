"""Rebuild all support-five to support-seven certificates in a private scratch copy."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

src = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as scratch:
    dest = Path(scratch)
    for path in src.iterdir():
        if path.suffix in ('.py','.cpp'):
            shutil.copyfile(path, dest/path.name)
    def run(*args, **kwargs):
        return subprocess.run(args, check=True, cwd=dest, **kwargs)
    def python(file):
        return run(sys.executable,file)
    from itertools import combinations
    candidates=set()
    for maxpos in range(5,8):
        for inner in combinations(range(1,maxpos),4):
            shape=(0,*inner,maxpos)
            if shape<=tuple(maxpos-i for i in reversed(shape)) and len({i+j for i in shape for j in shape})<=13:
                candidates.add(shape)
    assert candidates == {(0,1,2,3,4,5),(0,1,2,3,4,6),(0,1,2,3,5,6),(0,1,2,4,5,6),(0,1,2,3,4,7),(0,1,2,3,5,7),(0,2,3,4,5,7)}
    python('replay_five.py')
    for name in ('six14.py','six12.py','six11.py'):
        python(name)
    read = lambda name: json.loads((dest/name).read_text())
    assert len(read('six12_known.json')) == 29 and not read('six12_unknown.json')
    result = run(sys.executable,'six_val.py',capture_output=True,text=True)
    import ast
    assert ast.literal_eval(result.stdout) == {'inconsistent':10,'integer_laws':19,'specializations':363}
    rows=read('six11_unknown.json')+read('six11_known.json')
    data=''.join(' '.join(map(str,e+w+a))+'\n' for e,w,a in rows)
    assert data==(src/'six11-input.txt').read_text()
    run('clang++','-O3','-std=c++17','sixfilter.cpp','-o','sixfilter')
    with (dest/'six11-survive.txt').open('w') as out:
        run('./sixfilter',input=data,text=True,stdout=out)
    assert len((dest/'six11-survive.txt').read_text().splitlines())==56
    python('six11val.py')
    python('seven_shapes.py')
    python('seven14.py')
    print('Verified all computational branches for support sizes five, six and seven.')
