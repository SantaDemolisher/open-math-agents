import argparse
import pathlib
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('mode', choices=['search','verify','python'])
parser.add_argument('n', nargs='?', type=int, choices=range(27,45))
args = parser.parse_args()
with tempfile.TemporaryDirectory() as temp:
    exe = str(pathlib.Path(temp)/'koizumi')
    if args.mode != 'python':
        subprocess.run(['c++','-O3','-std=c++17',str(root/(args.mode+'.cpp')),'-o',exe], check=True)
    for n in ([args.n] if args.n else range(27,45)):
        certificate = root/'certificates'/f'{n}.txt'
        k = int(certificate.read_text().split()[1])
        if args.mode=='python':
            subprocess.run([sys.executable,str(root/'verify.py'),str(n),str(certificate)],check=True)
        elif args.mode=='verify':
            row=subprocess.check_output([exe,str(n),str(certificate)],text=True).split()
            if row[:2]!=[str(n),str(k)] or row[-1]!='verified':
                raise ValueError(row)
            print(*row,flush=True)
        else:
            lines=subprocess.check_output([exe,str(n),str(k-1)],text=True).splitlines()
            if lines[-1].split()[:3]!=['upper',str(n),str(k)]:
                raise ValueError(lines[-1])
            print(lines[-1],flush=True)
