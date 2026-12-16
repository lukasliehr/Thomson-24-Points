"""Enumerate the assignments and endpoint orbits under automorphisms of each triangulation."""
from audit import *
import json
from itertools import product
def orbits(r):
    E=decode(r['g6'].encode())
    edges=sorted(E);R=r['assignments']
    assert [list(e) for e in edges]==r['order']
    D=[frozenset(edges[j] for j in a['diagonals']) for a in R]
    G=list(maps(E,E))
    A=[];C=[];B=[]
    for i,di in enumerate(D):
        images=[(D.index(rename(g,di)),g) for g in G]
        if i!=min(j for j,g in images):continue
        A.append([r['line'],i])
        for k in R[i]['diagonals']:
            for v in edges[k]:
                assert sum(v in e for e in E)==6
                if v==min(g[v] for j,g in images if j==i):
                    C.append([r['line'],i,k,v])
        for pattern in product((0,1),repeat=6):
            sub=frozenset(e for e,on in zip(sorted(di),pattern) if on)
            if sorted(sub)==min(sorted(rename(g,sub)) for j,g in images if j==i):
                B.append([r['line'],i,[edges.index(e) for e in sorted(sub)]])
    return A,C,B
def run():
    data=json.loads(Path(__file__).with_name('cuts.json').read_bytes())
    allrows=[orbits(r) for r in data]
    arrays=[sum(list(x),[]) for x in zip(*allrows)]
    print('Assignment, corner and pattern orbits',[len(x) for x in arrays])
    text=json.dumps(arrays,separators=(',',':'))+'\n'
    path=Path(__file__).with_name('flags.json')
    if '--write' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
if __name__=='__main__':run()
