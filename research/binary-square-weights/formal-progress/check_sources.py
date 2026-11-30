"""Run from the pinned Mathlib environment using lake env python3 PATH/check_sources.py."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

src=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    cache=Path(tmp)
    env=dict(os.environ)
    env['LEAN_PATH']=str(cache)+os.pathsep+env.get('LEAN_PATH','')
    for mod in json.loads((src/'modules.json').read_text()):
        rel=Path(*mod.split('.'))
        out=(cache/rel).with_suffix('.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        print('Checking',mod,flush=True)
        r=subprocess.run(['lean','-o',str(out),str(rel.with_suffix('.lean'))],cwd=src,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(r.stdout,end='',flush=True)
        if r.returncode or 'sorryAx' in r.stdout:
            raise SystemExit(r.returncode or 1)
print('All formal sources passed.')
