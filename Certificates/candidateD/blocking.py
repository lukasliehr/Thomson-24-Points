"""Generate ordered defect representatives for a threshold on the 60 side roles."""
from audit import *
from collections import Counter
import json


def orbits(cases,aut):
    todo=set(cases)
    while todo:
        key=min(todo,key=lambda s:sorted(s))
        images={rename(p,key) for p in aut}
        assert images<=todo
        todo-=images
        yield key,len(images)


def unique_maps(H,K,matching):
    solutions={}
    for c,size in variants(matching):
        for p in maps(K|c,H):
            previous=solutions.setdefault(rename(p,c),p)
            assert any(tuple(previous[g[i]] for i in nodes)==p for g in group)
    return solutions


def export(source):
    _,_,K,T,matching=reference()
    stats=Counter()
    result=[]
    for row,line in enumerate(Path(source).read_bytes().splitlines(),1):
        H=decode(line)
        roles=unique_maps(H,K,matching)
        if not roles:
            continue
        assert len(roles) in (1,2)
        aut=list(maps(H,H))
        assert all(rename(p,c) in roles for p in aut for c in roles)
        edge_order=sorted(H)
        A=adj(H)
        C=H-frozenset.union(*roles)
        u,v=(list(roles)*2)[:2]
        U,V=u-v,v-u
        singles={frozenset([e]) for e in C}
        pairs={frozenset([x,y]) for x in U for y in V}
        def ids(S):
            return sorted(edge_order.index(e) for e in S)
        one_rows=[]
        two_rows=[]
        for S,n in orbits(singles,aut):
            x,=S
            deg=sum(len(A[i]) for i in x)
            stats[deg]+=1
            one_rows.append([ids(S)[0],n])
        for S,n in orbits(pairs,aut):
            assert all(len(A[i])==6 for e in S for i in e)
            stats["pairs"]+=1
            two_rows.append([ids(S&U)[0],ids(S&V)[0],n])
        print("Row",row,"automorphisms",len(aut),"singles",len(one_rows),"pairs",len(two_rows))
        result.append(dict(line=row,g6=line.decode(),order=edge_order,
                           assignments=[dict(diagonals=ids(c),permutation=p) for c,p in roles.items()],
                           C=ids(C),U=ids(U),V=ids(V),singles=one_rows,pairs=two_rows))
    assert stats=={10:24,11:98,12:21,"pairs":9}
    print("Totals by degree sum",dict(stats))
    return json.dumps(result,sort_keys=True,separators=(",",":"))+"\n"


if __name__=="__main__":
    text=export(sys.argv[1] if len(sys.argv)>1 else root/"area/pass4.g6")
    witness=Path(__file__).with_name("cuts.json")
    if "--write" in sys.argv[2:]:
        witness.write_text(text)
    else:
        assert witness.read_text()==text
        print("PASS. All defect representatives verified.")
