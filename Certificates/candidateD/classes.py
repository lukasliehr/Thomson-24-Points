"""Refine the assignment-side audit by the three true reference levels."""
from edges import *
from collections import Counter
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('cuts.json').read_bytes())
    X,G,K,T,M=reference()
    def classify(s):
        for a,b,j in [('.74','.75',4),('.698','.699',8),('.706','.707',12)]:
            if dec(a)<s and dec(b)>s:return j
        raise ValueError('side class')
    rows=[]
    for r in data:
        for i,j,A,tests in sides(r):
            perm=r['assignments'][j]['permutation']
            assert sorted(perm)==list(nodes)
            out=[0]*66
            for n,(x,y) in enumerate(r['order']):
                u,v=sorted((perm.index(x),perm.index(y)))
                if (u,v) in K:out[n]=classify(G[u][v])
            assert Counter(out)=={0:6,4:24,8:12,12:24}
            assert A==[z for z,w in enumerate(out) if w==4]
            assert all(out[e] for e,q,d in tests)
            # A stabilizer of the assignment has to respect the levels.
            D=decode(r['g6'].encode());E=sorted(D)
            R=set(E[u] for u,w in enumerate(out) if w==0)
            for g in maps(D,D):
                if rename(g,R)==R:
                    assert all(out[E.index(edge(g[u],g[v]))]==out[h] for h,(u,v) in enumerate(E))
            rows.append([i,j,out,[e for e,q,d in tests]])
    print('Reference orbit sizes',Counter(out[e] for i,j,out,tests in rows for e in tests))
    raw=json.dumps(rows,separators=(',',':'))+'\n'
    p=Path(__file__).with_name('classes.json')
    if '--write' in sys.argv:p.write_text(raw)
    else:assert raw==p.read_text()
