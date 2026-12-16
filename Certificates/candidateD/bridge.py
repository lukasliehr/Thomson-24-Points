"""Cross-check every combinatorial interface from the 156 hulls to the final labelling.
Use only dictionary, set and rational arithmetic in addition to the local orbit balls.
"""
from itertools import combinations, product
from collections import Counter
import json,sys
from audit import reference, rename, decode, O, root, nodes, dec, group
sys.path.insert(0,str(root/'labelled'))
import config as cfg
import roles
if not __debug__: raise RuntimeError('Assertions required')
def triangles(E):
    return {t for t in combinations(nodes,3) if all(e in E for e in combinations(t,2))}
def verify():
    local=[tuple(g) for g in O]
    order=[local.index(g) for g in cfg.rot]
    assert sorted(order)==list(nodes)
    assert all(group[order[i]][order[j]]==order[cfg.group[i][j]] for i in nodes for j in nodes)
    X,G,K,T,M=reference()
    K1={e for e in cfg.pairs if e[1] in cfg.K[e[0]]}
    assert K==rename(order,K1)
    q=roles.classes(True)
    assert set(q[4])==roles.square_sides()
    assert [len(q[k]) for k in (4,8,12)]==[24,12,24]
    f=triangles(K)
    assert len(f)==32
    assert {e for s in M for e in s}==rename(order,q[1])
    assert len({u for s in M for d in s for u in d})==24
    for (i,j),a in cfg.cent.items():
        b=G[order[i]][order[j]]
        m=a*10**12
        assert m.denominator==1
        unit=dec('.000000000001')
        assert b>unit*(int(m)-1) and unit*(int(m)+1)>b
    sides=rename(order,q[4])
    counts=Counter(e for t in f for e in combinations(t,2))
    assert all(counts[e]==(1 if e in sides else 2) for e in K)
    for choices in product(*M):
        E=K|frozenset(choices)
        new={tuple(sorted(d+(v,))) for d,s in zip(choices,M,strict=True) for v in s[1-s.index(d)]}
        assert len(new)==12 and triangles(E)==f|new
        assert all(n==2 for n in Counter(e for t in f|new for e in combinations(t,2)).values())
    rows=json.loads((root/'candidateD/cuts.json').read_bytes())
    lines=(root/'area/pass4.g6').read_bytes().splitlines()
    assert len(lines)==156 and len(rows)==7
    seen=set()
    for r in rows:
        key=lines[r['line']-1];D=decode(key);E=sorted(D)
        assert r['g6']==key.decode() and r['order']==list(map(list,E))
        diag=[]
        for a in r['assignments']:
            p=a['permutation']
            assert sorted(p)==list(nodes)
            R=frozenset(E[h] for h in a['diagonals'])
            assert D-R==rename(p,K) and len(R)==6
            ref=rename([p.index(i) for i in nodes],R)
            assert all(len(ref&frozenset(s))==1 for s in M)
            seen.update(rename(g,ref) for g in group)
            diag.append(R)
        assert len(set(diag))==len(diag) and len(diag) in (1,2)
        assert D-frozenset.union(*diag)==frozenset(E[h] for h in r['C'])
    assert len(seen)==64
    roles.check_classes()
    print('Labelled to local order',order)
    print('PASS. All 64 completions, 32 original triangles, 12 additional triangles,')
    print('seven hulls and nine stored assignments agree with the labelled proof.')
if __name__=='__main__':verify()
