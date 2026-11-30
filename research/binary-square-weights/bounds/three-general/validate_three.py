"""Independent checks on every emitted cell and the separately enumerated fixed-weight counts."""
from pathlib import Path
import json
import two_run_polyhedra as isl
from three_max import rule,section
base=Path(__file__).resolve().parent
count=isl.bind('set_count_val',isl.P,isl.P)
number=isl.bind('val_get_num_si',isl.C.c_long,isl.P)
freevalue=isl.bind('val_free',isl.P,isl.P)
def main():
    records=[json.loads(x) for x in (base/'three-spectrum.jsonl').read_text().splitlines()]
    small=[0]*len(records)
    larger=rule('a+b+c>=6 and (x+y>2*(a+b+c)-7 or (x+y=2*(a+b+c)-7 and (c>1 or (c=1 and y<a+b+c-3))))')
    seen=0
    for st in json.loads((base/'three-all-cells.json').read_text()):
        R=isl.read(isl.ctx,st.encode());assert R
        assert not section(R,larger),'found a larger three-run integer'
        for i,record in enumerate(records):
            S=section(R,rule('a+b+c='+str(record['k'])))
            if S:
                v=count(S);small[i]+=number(v);freevalue(v);isl.free(S)
        isl.free(R);seen+=1
    assert small==[v['count'] for v in records],small
    print(f'{seen} cells checked against the unrestricted maximum inequality; counts agree at every k from {records[0]["k"]} through {records[-1]["k"]}.')
if __name__=='__main__':main()
