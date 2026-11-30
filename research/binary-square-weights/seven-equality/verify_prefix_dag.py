"""Check the 87-state prefix certificate against exact collision feasibility."""
from collections import Counter
from itertools import combinations
from prefix_dag import walk,rows,pairs,add_row,feasible
def analyze():
    visited=set();rayset=set();branches=0
    def check(b):
        nonlocal branches
        if b in visited:return
        visited.add(b)
        n=walk(b)
        if n[0]=='ray':
            r=n[1]
            assert r[0]==0 and all(i<j for i,j in zip(r,r[1:]))
            assert len({i+j for i in r for j in r})<=14
            rayset.add(r);return
        ids,links=n[1:]
        assert len(ids)==len(set(ids))==15
        for i,j in combinations(ids,2):
            delta=tuple(x-y for x,y in zip(rows[i],rows[j]))
            child=add_row(b,delta)
            if feasible(child,5):
                assert len(child)==1+len(b) and links[i,j]==child
                check(child);branches+=1
            else:assert (i,j) not in links
    check(())
    seven={s+(x,) for s in rayset for x in range(s[-1]+1,2*s[-1]+1) if len({a+b for a in s+(x,) for b in s+(x,)})<=16}
    expected={s for s in combinations(range(10),7) if s[0]==0 and len({a+b for a in s for b in s})<=16}
    assert seven==expected and len(seven)==32
    hist=Counter(map(len,visited)); assert hist=={0:1,1:4,2:14,3:36,4:32} and len(rayset)==29 and branches==268
    print('Verified',len(visited),'states,',branches,'feasible pair-collision edges,',len(rayset),'six-position rays,',len(seven),'oriented seven-position shapes.')
if __name__=='__main__':analyze()
