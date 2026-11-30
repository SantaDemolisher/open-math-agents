"""Seven-bit certificates grouped by number of distinct positive weights."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import time
from math import comb
import flat_curvature as flats
import four_bit_curvature as curv

BASE=Path(__file__).parent

def replace_once(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)

def sources(limit):
    assert 1<=limit<=6
    assert comb(7,3)<64 and 6*7+6<=64
    a=(BASE/'arrangement.cpp').read_text()
    b=(BASE/'verify_flats.cpp').read_text()
    a=replace_once(a,'n=argc==2 ? std::atoi(argv[1]):6;','n=7;')
    b=replace_once(b,'n=argc==2 ? std::atoi(argv[1]):6;','n=7;')
    a=replace_once(a,'if(n<1 || n>Max)return 2;',f'static_assert(Max>={limit});')
    b=replace_once(b,'if(n<1 || n>M)return 2;',f'static_assert(M>={limit});')
    a=replace_once(a,'        handle(comp);',f'        if(comp.size()<={limit})handle(comp);')
    b=replace_once(b,'if(!remain){run(comp);return;}',f'if(!remain){{if(comp.size()<={limit})run(comp);return;}}')
    for old in ('5*__builtin_popcount',):
        a=replace_once(a,old,'6*__builtin_popcount')
        b=replace_once(b,old,'6*__builtin_popcount')
    return {'seven_rows':a,'seven_cones':b}

def enumerate_laws(out,limit):
    out.mkdir(exist_ok=True,parents=True)
    info={}
    for stem,code in sources(limit).items():
        src=out/(stem+'.cpp');src.write_text(code)
        exe=out/stem; data=out/(stem+'.txt')
        subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        start=time.monotonic()
        with data.open('w') as fp:
            run=subprocess.run([str(exe)],check=True,stdout=fp,stderr=subprocess.PIPE,text=True)
        info[stem]={'stderr':run.stderr.strip(),'elapsed_seconds':round(time.monotonic()-start,3),
                    'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
                    'data_sha256':hashlib.sha256(data.read_bytes()).hexdigest()}
    rows=(out/'seven_rows.txt').read_text().splitlines()
    by_row={tuple(int(x) for x in l.split('|')[2].split()) for l in rows}
    by_cone={tuple(map(int,l.split())) for l in (out/'seven_cones.txt').read_text().splitlines()}
    assert len(rows)==len(by_row) and by_row==by_cone
    info['unique_laws']=len(by_row)
    return info

def curvature(out,limit):
    curv.N=7;curv.SMALL=curv.U//1024
    leaves=nodes=0;worst=None
    start=time.monotonic()
    for line in (out/'seven_rows.txt').read_text().splitlines():
        cs,r,fields=line.split('|')
        comp=tuple(map(int,cs.split()))
        assert sum(comp)==7 and all(z>0 for z in comp) and len(comp)<=limit
        coords=tuple(map(int,r.split()));k=len(comp)
        assert len(coords)%k==0
        basis=tuple(coords[i:i+k] for i in range(0,len(coords),k))
        entries=tuple(sorted(tuple((int(x)>>(6*j))&63 for j in range(8)) for x in fields.split()))
        assert all(sum(v[j] for v in entries)==comb(7,j) for j in range(8))
        flats.check_law(comp,basis,entries)
        l,n,h=curv.verify(entries)
        leaves+=l;nodes+=n;worst=h if worst is None else max(worst,h)
    return {'leaves':leaves,'nodes':nodes,'largest_curvature_upper_numerator':worst,
            'scale':curv.U,'lower_bias':'1/1024','elapsed_seconds':round(time.monotonic()-start,3)}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('test_dir',type=Path)
    ap.add_argument('--distinct',type=int,default=4)
    ap.add_argument('--geometry-only',action='store_true')
    args=ap.parse_args()
    dest=args.test_dir.resolve()
    geom=enumerate_laws(dest,args.distinct)
    info={'bits':7,'max_distinct_weights':args.distinct,'geometry':geom}
    if not args.geometry_only:info['curvature']=curvature(dest,args.distinct)
    print(json.dumps(info,indent=2))

if __name__=='__main__':main()
