import argparse
import pathlib
import subprocess
import tempfile

root=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('N',type=int,choices=range(27,45),nargs='?')
args=p.parse_args()
with tempfile.TemporaryDirectory() as tmp:
    exe=str(pathlib.Path(tmp)/'audit')
    subprocess.run(['c++','-O3','-std=c++17',str(root/'audit.cpp'),'-o',exe],check=True)
    for n in ([args.N] if args.N else range(27,45)):
        forms=pathlib.Path(tmp)/f'{n}.txt'
        subprocess.run([exe,str(n),str(root/'certificates'/f'{n}.txt'),str(forms)],check=True)
        if forms.read_bytes()!=(root/'forms'/f'{n}.txt').read_bytes():
            raise ValueError(f'Classification mismatch at N={n}')
