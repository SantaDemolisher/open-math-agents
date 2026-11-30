"""Replay all finite searches in an isolated temporary folder inside this lane."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parent
programs = ['five11.py', 'five10.py', 'five9.py', 'prep5ap.py', 'extra5ap.py',
            'five10filter.cpp', 'five9filter.cpp', 'fivecoupled.py']
with tempfile.TemporaryDirectory(dir=source) as scratch:
    directory = Path(scratch)
    for name in programs:
        shutil.copyfile(source / name, directory / name)
    def run(args, **kwargs):
        subprocess.run(args, cwd=directory, check=True, **kwargs)
    def python(name):
        run([sys.executable, name])
    for name in programs[:5]:
        python(name)
    rows = json.loads((directory / 'five10_rows.json').read_text())
    assert len(rows) == 224
    assert json.loads((directory / 'five11_rows.json').read_text()) == []
    (directory / 'five10-input.txt').write_text(''.join(
        ' '.join(map(str, e+w+a))+'\n' for _,e,w,a in rows))
    for size in (10,9):
        name = f'five{size}filter'
        run(['clang++','-std=c++17','-O3',name+'.cpp','-o',name])
        for stem in (['five10'] if size==10 else ['five9','five9-extra']):
            with (directory/(stem+'-input.txt')).open() as inp, (directory/(stem+'-survive.txt')).open('w') as out:
                run(['./'+name],stdin=inp,stdout=out)
    assert (directory/'five10-survive.txt').stat().st_size==0
    python('fivecoupled.py')
