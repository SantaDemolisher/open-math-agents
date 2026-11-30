"""Verify W(P²)>=26 for ten occupied coefficients and a concrete upper bound of 27."""
from pathlib import Path
import shutil,subprocess,tempfile
import pure_slots,peeled
from verify_minima import square_weight

def main():
    m,T,K=10,25,4
    assert square_weight(range(m),(32,16,16,8,8,8,4,2,2,1))==27
    d=pure_slots.search(m,T);root=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'verify'
        subprocess.run([shutil.which('c++') or 'clang++','-O3','-std=c++17',str(root/'residue_peeled.cpp'),'-o',str(binary)],check=True)
        n=0
        with (Path(tmp)/'data').open('w+') as f:
            for law in d['survive']:
                for r in peeled.profiles(law,m,K):
                    n+=1;out=[m,T,K,len(r['slots']),*r['s'],*r['t'],*[int(i in r['forced']) for i in range(m)]]
                    for degree,known,slot in r['slots']:
                        out.extend((degree,int(degree in r['e']),known,len(slot)))
                        for term in slot:out.extend(term)
                    print(*out,file=f)
            f.seek(0)
            proc=subprocess.run([binary],stdin=f,capture_output=True,check=True,text=True)
        assert proc.stdout=='' and proc.stderr.strip()==f'{n} profiles, 0 modular survivors'
    print(f'Ten occupied coefficients: 26 <= minimum <= 27; {d["shapes"]} shapes, {d["tested"]} exception sets, {n} valuation profiles.')
if __name__=='__main__':main()
