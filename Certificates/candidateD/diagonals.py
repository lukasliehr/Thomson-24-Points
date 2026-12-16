"""Orbits of diagonals for each retained assignment."""
from flags import *
def sources():
    data=json.loads(Path(__file__).with_name('cuts.json').read_bytes())
    for r in data:
        i=r['line'];E=decode(r['g6'].encode());G=list(maps(E,E));edges=sorted(E)
        R=[frozenset(edges[j] for j in a['diagonals']) for a in r['assignments']]
        for j,d in enumerate(R):
            for e in sorted(d):
                W=min((R.index(rename(g,d)),edges.index(next(iter(rename(g,[e]))))) for g in G)
                if W==(j,edges.index(e)):yield i,j,edges.index(e)
if __name__=='__main__':
    data=sorted(sources())
    print('Diagonal orbits',len(data),data)
    text=json.dumps(data,separators=(',',':'))+'\n'
    path=Path(__file__).with_name('diagonals.json')
    if '--write' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
