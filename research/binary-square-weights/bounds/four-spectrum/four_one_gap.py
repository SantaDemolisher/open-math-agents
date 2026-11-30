"""Project all equal-weight disjoint concatenations of two one-gap run pairs."""
from pathlib import Path
import three_global as e
import two_run_polyhedra as isl
import json
map_read=isl.bind('map_read_from_str',isl.P,isl.P,isl.C.c_char_p)
apply=isl.bind('set_apply',isl.P,isl.P,isl.P)
a,b,u,v=e.A,e.B,e.G,e.C
def make(low,high):
    return [(e.const(0),-1),(low,-1),(e.add(e.add(low,high),e.const(1)),1)]
def square(terms):
    return [(e.add(e.add(t,w),e.const(int(i!=j))),s*h) for i,(t,s) in enumerate(terms) for j,(w,h) in enumerate(terms[:i+1])]
X=make(a,b);Y=make(u,v)
expressions=[square(X),square(Y),[(e.add(t,w),s*h) for t,s in X for w,h in Y]]
images=[];hits=[];leaves=0
def stage(i,R,weight):
    global leaves
    if i==3:
        leaves+=1
        S=e.section(R,e.show(weight)+'=a+b+g+c')
        if S:
            hits.append(isl.to_str(S).decode())
            m=map_read(isl.ctx,b'{[a,b,g,c]->[k]: k=a+b+g+c}')
            images.append(apply(S,m))
        return
    terms=expressions[i]
    e.laws(terms,R,list(range(1,len(terms))),e.const(0),1,e.const(0),lambda S,part:stage(i+1,S,e.add(weight,part)))
def main():
    R=e.parse('a>=1 and b>=1 and g>=1 and c>=1');stage(0,R,e.const(0));isl.free(R)
    total=isl.read(isl.ctx,b'{[k]:1=0}')
    for S in images:total=isl.union(total,S)
    total=isl.simplify(total)
    print(leaves,'terminal cells;',len(hits),'equality cells; image:',isl.to_str(total).decode(),flush=True)
    expected=isl.read(isl.ctx,b'{[k]:k=12 or k=16 or k>=18}')
    for left,right in [(total,expected),(expected,total)]:
        residue=isl.sub(isl.copy(left),isl.copy(right))
        assert isl.empty(residue)==1,isl.to_str(residue).decode()
        isl.free(residue)
    Path(__file__).with_name('four-one-gap-cells.json').write_text(json.dumps(hits,indent=1)+'\n')
if __name__=='__main__':main()
