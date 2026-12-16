"""Orbits of sides, keeping track of which assignment is in use."""
from flags import *
def sides(r):
    i=r['line'];E=decode(r['g6'].encode());G=list(maps(E,E));edges=sorted(E)
    R=[frozenset(edges[j] for j in a['diagonals']) for a in r['assignments']]
    N=adj(E)
    for j,d in enumerate(R):
        squares=set()
        for u,v in d:
            for k in N[u]&N[v]:
                squares.update([edge(u,k),edge(v,k)])
        assert len(squares)==24
        out=[]
        for p in sorted(E-d):
            W=min((R.index(rename(g,d)),edges.index(next(iter(rename(g,[p]))))) for g in G)
            if W==(j,edges.index(p)):out.append([edges.index(p),1 if p in squares else 0,sum(len(N[t]) for t in p)])
        if out:yield [i,j,sorted(edges.index(v) for v in squares),out]
def run():
    data=json.loads(Path(__file__).with_name('cuts.json').read_bytes())
    allrows=[q for r in data for q in sides(r)]
    print('Assignment and side orbits',len(allrows),[sum(w[1] for w in t[-1]) for t in allrows],sum(len(t[-1]) for t in allrows))
    text=json.dumps(allrows,separators=(',',':'))+'\n'
    path=Path(__file__).with_name('edges.json')
    if '--write' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
if __name__=='__main__':run()
