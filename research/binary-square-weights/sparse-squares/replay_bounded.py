"""Recompute the run-count covering for each certified cap."""
from pathlib import Path
import json
from low_squares import classify
from verify_low_squares import verify
from functools import lru_cache
b=Path(__file__).resolve().parent
for r in range(1,10):verify(r)
solve=lru_cache(None)(classify)
for weight,(cap,rows) in json.loads((b/'bounded-manifest.json').read_text()).items():
    assert [row[0] for row in rows]==list(range(10,cap+1))
    for r,t,c,name in rows:
        assert t>=int(weight) and (c is None or c>=cap)
        data=solve(r,t,c)
        assert data==json.loads((b/name).read_text()) and not data['cells'][int(weight)]
    print(f'Classified odd roots of input weight at most {cap} with square weight {weight}.')
