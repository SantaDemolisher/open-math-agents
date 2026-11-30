"""Check exactly six distinct weights, by the position of their repeated weight."""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import time
import seven_few_weights as few

BASE=Path(__file__).parent
def stable_key(fields):
    a=array('Q',map(int,fields.split()))
    assert a.itemsize==8
    return a.tobytes()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('repeat_position',type=int)
    parser.add_argument('--reuse-row',action='store_true',help='use an existing row file and revalidate exact equality against the cone enumerator')
    args=parser.parse_args(); pos=args.repeat_position;assert 0<=pos<6
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    local=out/('repeat_'+str(pos));local.mkdir(exist_ok=True)
    stats={'ordered_position_of_repeated_positive_weight':pos+1}
    for name,source in few.sources(6).items():
        source=few.replace_once(source,'comp.size()<=6',f'comp.size()==6 && comp[{pos}]==2')
        # Check nonnegative feasibility before storing huge numbers of infeasible spaces.
        # This changes re-testing time, never membership in the enumerated feasible set.
        if name=='seven_rows':
            source=few.replace_once(source,'if(t.rank>s.rank && seen.insert(t).second && positive_kernel(t))queue.push_back(t);',
                'if(t.rank>s.rank && !seen.count(t) && positive_kernel(t)) { seen.insert(t); queue.push_back(t); }')
            source=few.replace_once(source,'++valid;','assert(queue.size()<900000); ++valid;')
        else:
            source=few.replace_once(source,'Cone c=queue[i];','assert(queue.size()<900000); Cone c=queue[i];')
        src=local/(name+'.cpp')
        if args.reuse_row and name=='seven_rows':
            assert src.read_text()==source
            txt=local/(name+'.txt')
            stats[name]={'sha256':hash_file(txt),'status':'existing row file, exact cone equality checked below'}
            continue
        src.write_text(source)
        exe=local/name;subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        txt=local/(name+'.txt');start=time.monotonic()
        with txt.open('w') as fd:
            z=subprocess.run([str(exe)],stdout=fd,stderr=subprocess.PIPE,text=True,check=True)
        stats[name]={'seconds':round(time.monotonic()-start,3),'stderr':z.stderr.strip(),
                      'sha256':hash_file(txt)}
    # Exact binary equality, not a hash-based equality check.
    cones={stable_key(row) for row in (local/'seven_cones.txt').open()}
    row_count=0
    with (local/'seven_rows.txt').open() as fp:
        for row in fp:
            cones.remove(stable_key(row.split('|')[2]))
            row_count+=1
    assert not cones
    db=sqlite3.connect(out/'union.sqlite')
    db.execute('CREATE TABLE IF NOT EXISTS laws (mass BLOB PRIMARY KEY) WITHOUT ROWID')
    # Each completed shard must be integrated just once for its recorded new-law count.
    db.execute('CREATE TABLE IF NOT EXISTS shards (position INTEGER PRIMARY KEY)')
    assert not db.execute('SELECT 1 FROM shards WHERE position=?',(pos,)).fetchone()
    fresh=0
    with (local/'seven_rows.txt').open() as fp, (local/'unseen_rows.txt').open('w') as output:
        for row in fp:
            key=stable_key(row.split('|')[2])
            if db.execute('INSERT OR IGNORE INTO laws VALUES(?)',(key,)).rowcount:
                fresh+=1;output.write(row)
    if fresh:
        proc=subprocess.run([str(out/'seven_interval'),str(out/'log_grid.txt'),str(local/'unseen_rows.txt')],
                            capture_output=True,text=True,check=True)
        checked=json.loads(proc.stdout);assert checked['laws']==fresh
        stats['new_curvature']=checked
    db.execute('INSERT INTO shards VALUES(?)',(pos,))
    db.commit()
    stats['laws_in_shard']=row_count;stats['new_laws']=fresh
    stats['union_laws']=db.execute('SELECT count(*) FROM laws').fetchone()[0]
    db.close()
    print(json.dumps(stats,indent=2))

def hash_file(path):
    with path.open('rb') as fp:
        obj=hashlib.sha256()
        for chunk in iter(lambda:fp.read(1<<20),b''):obj.update(chunk)
        return obj.hexdigest()

if __name__=='__main__':main()
