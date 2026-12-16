"""Enumerate the D charts and all embeddings of the candidate edge set."""
from pathlib import Path
from itertools import combinations, product
import sys
root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"local"))
from check import candidate, dot, dec, act, O

if not __debug__:
    raise RuntimeError("Enable assertions")

nodes = range(24)
pairs = list(combinations(nodes,2))
group = [tuple(O.index(act(g,h)) for h in O) for g in O]


def edge(a,b):
    return (a,b) if a<b else (b,a)


def rename(pi, E):
    return frozenset(edge(pi[i],pi[j]) for i,j in E)


def adj(E):
    return [{j for j in nodes if edge(i,j) in E} for i in nodes]


def reference():
    X = [f[2] for f in candidate()]
    G = [[dot(x,y) for y in X] for x in X]
    masks = []
    for cutoff,card in [(".60",60),(".40",72),(".17",108)]:
        A = frozenset(e for e in pairs if G[e[0]][e[1]] > dec(cutoff))
        assert len(A)==card
        assert all(dec(cutoff)>G[i][j] for i,j in pairs if (i,j) not in A)
        masks.append(A)
    K,F,T = masks
    assert all(rename(g,k)==k for g in group for k in masks)
    A = adj(K)
    assert all(len(v)==5 for v in A)
    matching = []
    for i,j in sorted(F-K):
        x,y = A[i]&A[j]
        assert A[x]&A[y]=={i,j} and edge(x,y) in F-K
        if (i,j)<edge(x,y):
            matching.append(((i,j),edge(x,y)))
    assert len(matching)==6 and set.union(*(set(a+b) for a,b in matching))==set(nodes)
    assert all(len({i for i in q if i in A[x]})==2
               for a,b in matching for q in (a+b,) for x in q)
    return X,G,K,T,matching


def variants(matching):
    seen = set()
    for c in product(*matching):
        c = frozenset(c)
        if c in seen:
            continue
        orbit = {rename(g,c) for g in group}
        seen.update(orbit)
        yield c,len(orbit)
    assert len(seen)==64


def decode(raw):
    assert len(raw)==47 and raw[0]==87
    assert all(63<=x<=126 for x in raw[1:])
    bits = [(x-63)>>k & 1 for x in raw[1:] for k in range(5,-1,-1)]
    order = [(i,j) for j in nodes for i in range(j)]
    return frozenset(e for e,b in zip(order,bits,strict=True) if b)


def color(A):
    return [tuple(sorted(len(A[j]) for j in A[i])) for i in nodes]


def maps(E,F):
    """Propagate every orientation of one face across the triangle dual."""
    A,B = adj(E),adj(F)
    a,b = color(A),color(B)
    if sorted(a)!=sorted(b):
        return
    assert all(len(A[i]&A[j])==2 for i,j in E)
    assert all(len(B[i]&B[j])==2 for i,j in F)
    x,y = min(E)
    z = min(A[x]&A[y])
    for u in nodes:
        if b[u]!=a[x]:
            continue
        for v in B[u]:
            if b[v]!=a[y]:
                continue
            for w in B[u]&B[v]:
                if b[w]!=a[z]:
                    continue
                p = {x:u,y:v,z:w}
                queue = [(x,y,z)]
                done = set()
                for face in queue:
                    if frozenset(face) in done:
                        continue
                    done.add(frozenset(face))
                    i,j,k = face
                    for r,s,t in ((i,j,k),(j,k,i),(k,i,j)):
                        h, = (A[r]&A[s])-{t}
                        d, = (B[p[r]]&B[p[s]])-{p[t]}
                        if a[h]!=b[d] or (p[h]!=d if h in p else d in p.values()):
                            break
                        p[h]=d
                        queue.append((r,s,h))
                    else:
                        continue
                    break
                else:
                    assert len(p)==24 and len(done)==44
                    pi=tuple(p[k] for k in nodes)
                    assert sorted(pi)==list(nodes) and rename(pi,E)==F
                    yield pi


def audit(source):
    _,_,K,_,matching = reference()
    data = list(variants(matching))
    assert len(data)==8
    print("Completion orbits under the 24 rotations", [size for c,size in data])
    print("Rows counted from 1. Diagonal lists use graph labels counted from 0.")
    totals = []
    hits = set()
    for id,line in enumerate(Path(source).read_bytes().splitlines(),1):
        H=decode(line)
        roles={}
        indices=set()
        for k,(c,size) in enumerate(data):
            for pi in maps(K|c,H):
                cut = rename(pi,c)
                assert H-cut == rename(pi,K)
                previous = roles.setdefault(cut,pi)
                assert any(tuple(previous[g[i]] for i in nodes)==pi for g in group)
                indices.add(k)
        if not roles:
            continue
        assert not hits&indices
        hits |= indices
        totals.append((id,len(roles)))
        print("Row",id,"orbits",sorted(indices),"assignments",len(roles))
        for cut,pi in sorted(roles.items(),key=lambda z:sorted(z[0])):
            print("  Remove",sorted(cut))
            print("  Map",*pi)
    assert sorted(n for _,n in totals)==[1,1,1,1,1,2,2]
    assert len(hits)==8
    print("Seven triangulations covered. Distinct assignments",sum(n for _,n in totals))


if __name__=="__main__":
    audit(sys.argv[1] if len(sys.argv)>1 else root/"area/pass4.g6")
