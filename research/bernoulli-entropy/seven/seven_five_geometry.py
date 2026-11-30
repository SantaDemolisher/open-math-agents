"""Independent enumeration only for exactly five distinct seven-bit weights."""
from pathlib import Path
import argparse,hashlib,json,subprocess,time
import seven_few_weights as few

def enumerate_exactly_five(out):
    out.mkdir(parents=True,exist_ok=True)
    results={}
    for name,src in few.sources(5).items():
        src=few.replace_once(src,'comp.size()<=5','comp.size()==5')
        path=out/(name+'.cpp');path.write_text(src)
        prog=out/name
        subprocess.run(['c++','-std=c++17','-O3',str(path),'-o',str(prog)],check=True)
        start=time.monotonic()
        txt=out/(name+'.txt')
        with txt.open('w') as dest:
            result=subprocess.run([str(prog)],stdout=dest,stderr=subprocess.PIPE,text=True,check=True)
        results[name]={'stderr':result.stderr.strip(),'seconds':round(time.monotonic()-start,3),
                       'sha256':hashlib.sha256(txt.read_bytes()).hexdigest()}
    rows={tuple(map(int,l.split('|')[-1].split())) for l in (out/'seven_rows.txt').open()}
    cols={tuple(map(int,l.split())) for l in (out/'seven_cones.txt').open()}
    assert cols==rows
    return results,len(rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    args=parser.parse_args()
    info,count=enumerate_exactly_five(args.directory.resolve())
    print(json.dumps({'subcase':'exactly five distinct seven-bit weights','laws':count,'enumeration':info},indent=2))
