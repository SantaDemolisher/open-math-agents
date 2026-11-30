"""Sharp minimum for nine coefficients, with regenerated valuation certificates."""
from pathlib import Path
import shutil,subprocess,tempfile
import pure_slots,peeled
from verify_minima import square_weight
root=Path(__file__).resolve().parent
def main():
    m,T,K=9,22,4
    assert square_weight(range(m),(16,16,8,8,8,4,2,2,1))==23
    data=pure_slots.search(m,T)
    count=0
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'residue'
        cxx=shutil.which('c++') or shutil.which('clang++')
        if not cxx:raise RuntimeError('A C++17 compiler is required.')
        subprocess.run([cxx,'-O3','-std=c++17',str(root/'residue_peeled.cpp'),'-o',str(binary)],check=True)
        profiles=Path(tmp)/'profiles.txt'
        with profiles.open('w') as f:
            for law in data['survive']:
                for rec in peeled.profiles(law,m,K):
                    count+=1
                    out=[m,T,K,len(rec['slots']),*rec['s'],*rec['t']]
                    out += [int(i in rec['forced']) for i in range(m)]
                    for degree,known,slot in rec['slots']:
                        out += [degree,int(degree in rec['e']),known,len(slot)]
                        for term in slot:out.extend(term)
                    print(*out,file=f)
        with profiles.open() as f:
            p=subprocess.run([binary],stdin=f,capture_output=True,text=True,check=True)
        if p.stdout or p.stderr.strip()!=f'{count} profiles, 0 modular survivors':
            raise RuntimeError((p.stdout,p.stderr))
    print(f"9 occupied coefficients: minimum 23, {data['shapes']} shapes, {data['tested']} exception patterns, {count} valuation profiles; all excluded.")
if __name__=='__main__':main()
