"""Role supports in a triangulation containing the 60-edge snub graph."""
from config import Q,cent,pairs,K,F,combinations,product
def classes(low=False):
    types=(1,9,13,14)+( (4,8,12) if low else () )
    return {j:[e for e in pairs if cent[e]==cent[0,j]] for j in types}
def domains(j,lo,hi,active=False,low=None):
    if j in (4,8,12):
        threshold=Q(str(low))
        if Q(str(lo))>=threshold:threshold=(lo+hi)/2
        assert lo<threshold<hi
        return [(lo,threshold),(threshold,hi)]
    if j==1:
        m=Q('.54') if active else Q('.4112')
        return [(lo,Q('.509')),(m,hi),(lo,Q('.516')),(m,Q('.542')),(lo,Q('.521')),(Q('.4112'),Q('.54'))]
    if j==13:
        return [(lo,Q('.251')),(Q('-.546'),hi)]
    return [(lo,Q('.486')),(lo,hi)]
def square_sides():
    out=[]
    for a,b in classes()[1]:
        out.extend(tuple(sorted((a,j))) for j in K[a]&K[b])
        out.extend(tuple(sorted((b,j))) for j in K[a]&K[b])
    edges=set(out)
    assert len(edges)==24 and all(out.count(e)==2 for e in edges)
    return edges
def check_classes():
    sq=[set(t) for t in combinations(range(24),4) if all(len(K[i]&set(t))==2 for i in t)]
    assert len(sq)==6
    diagonals=[[e for e in combinations(sorted(t),2) if e[1] not in K[e[0]]] for t in sq]
    assert all(len(d)==2 for d in diagonals)
    parts=classes()
    assert {e for j,es in classes(True).items() if j in (4,8,12) for e in es}=={(i,j) for i,j in pairs if j in K[i]}
    assert square_sides()=={e for q in sq for e in pairs if set(e)<=q and e[1] in K[e[0]]}
    assert set(parts[1])==set(sum(diagonals,[]))
    for j in (9,13,14):
        assert len(parts[j])==24
        c=int(j!=13)
        for i,k in parts[j]:
            assert k not in F[i] and len(K[i]&K[k])==c and len(F[i]&F[k])==c+1
    for ds in product(*diagonals):
        D=[set(s) for s in K]
        for a,b in ds:
            D[a].add(b)
            D[b].add(a)
        for j in (9,13,14):
            c=int(j!=13)
            assert sum(len(D[i]&D[k])==c for i,k in parts[j])==12
            if j==13:
                for i,k in parts[j]:
                    for h in D[i]&D[k]:assert h in K[i] or h in K[k]
    a,b=Q('.54'),Q('.4112')
    assert (a*b+Q('.546'))**2>(1-a*a)*(1-b*b)
if __name__=="__main__":check_classes()
