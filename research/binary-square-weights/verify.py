"""Rebuild all finite exclusions for the weight-fourteen polynomial criterion."""
import json
import os
from pathlib import Path
import subprocess
import sys

if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    raise SystemExit("Run with Python assertions enabled.")

root = Path(__file__).resolve().parent

def run(directory, name):
    return subprocess.run([sys.executable, "-B", name], cwd=root / directory,
                          check=True, text=True, stdout=subprocess.PIPE).stdout

pair = json.loads(run("two", "certify_pairs.py"))
assert pair == json.loads((root/"two"/"pairs-certificate.json").read_text())
print("Two occupied coefficients passed.", flush=True)

for name in ("heavy.py", "fixed.py", "binom.py"):
    print(name, run("three", name).strip(), flush=True)
for name, reference in (("check_three.py","three-check.txt"),
                        ("check_ap.py","ap-check.txt"),("check_one.py","one-check.txt")):
    result = run("three-four", name)
    assert result.strip() == (root/"three-four"/reference).read_text().strip(), name
    print(name, "passed.", flush=True)

print(run("five-seven", "verify.py"), flush=True)
print("All finite exclusion checks passed.", flush=True)
