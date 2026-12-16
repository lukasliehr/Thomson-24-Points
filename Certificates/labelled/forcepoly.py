"""Stationarity cuts on the d54 box or its subsets. See forcecuts/PROOF.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
from types import SimpleNamespace
import json
import sys
from config import group, pairs, cent, boxes

if not __debug__:
    raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"pair"))
from univariate import prove_nonneg, compose, padd

DEN = 10**18
limits = dict(zip(pairs,boxes(2000,mode="d54"),strict=True))
raw = json.loads(Path(__file__).with_suffix(".json").read_bytes())


@lru_cache(None)
def certified(label,a,b):
    # Prove |p(t) - (2-2t)^(-3/2)| <= q(t) for a <= t <= b.
    row = raw[str(label)]
    assert list(map(len,row)) == [9,11]
    assert all(type(v)==int for poly in row for v in poly)
    p,q = (tuple(Q(v,DEN) for v in poly) for poly in row)
    lo = Q(isqrt(int((2-2*b)*10**36)),10**18)
    hi = Q(1+isqrt(int((2-2*a)*10**36)),10**18)
    assert 0<lo and lo*lo<=2-2*b and 2-2*a<=hi*hi
    for d in (-1,1):
        poly = padd(q,[d*t for t in p])
        R = [-Q(d),Q(0),Q(0)]+compose(poly,[Q(1),Q(0),-Q(1,2)])
        assert prove_nonneg(R,lo,hi,True)[0]
    return p,q


def domain(pair_bounds):
    """Check that the proposed pair intervals lie in the proved d54 envelope."""
    for e in pairs:
        a,b = limits[e]
        lo,hi = pair_bounds[e]
        assert a<=lo<=hi<=b, (e,a,lo,hi,b)


@lru_cache(None)
def functions():
    return {e:certified(cent[e],*limits[e]) for e in pairs}


# The regular group action makes the e-th target of vertex i unique.
assert sorted(g[0] for g in group)==list(range(24))
relative = {g[0]: {g[k]:k for k in range(1,24)} for g in group}
sign = (0,1,-1,1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1,-1,1,1,-1,1,-1,1)


@lru_cache(None)
def addend(u,v,w,a,b,s):
    # u,v,w index the three axes of a triangle. a,b are the first two edges.
    p,q = functions()[a]
    r,z = functions()[b]
    out={}
    def add(i,j,k,x):
        d=[0,0,0]
        d[u],d[v],d[w]=i,j,k
        t=tuple(d)
        out[t]=out.get(t,0)+x
    for i,x in enumerate(q):
        add(i,0,0,x)
    for i,x in enumerate(z):
        add(0,i,0,x/22)
    for i,x in enumerate(r):
        add(0,i,0,s*x/22)
        add(0,i+2,0,-s*x/22)
    for i,x in enumerate(p):
        add(i,0,1,s*x)
        add(i+1,1,0,-s*x)
    return tuple(out.items())


@lru_cache(None)
def records(t):
    es=list(combinations(t,2))
    ans=[]
    for i in t:
        for j,k in ((a,b) for a in t for b in t if i!=a and i!=b and a!=b):
            a=tuple(sorted((i,j)))
            b=tuple(sorted((i,k)))
            u,v=es.index(a),es.index(b)
            ans.append((relative[i][k],(u,v,3-u-v,a,b)))
    return tuple(ans)


@lru_cache(None)
def source(index):
    # 0 aggregates the active54 signs. 1..23 use the individual signs.
    # 24..46 use the opposite signs for those same targets.
    assert type(index)==int and 0<=index<=46
    def rows(t):
        out={}
        for k,r in records(t):
            if index not in (0,k,k+23):
                continue
            s=sign[k] if index<=23 else -sign[k]
            for a,x in addend(*r,s):
                out[a]=out.get(a,0)+x
        return out
    return SimpleNamespace(rows=rows,CONSTANT=Q(0),domain=domain)


if __name__=="__main__":
    functions()
    print("All 16 labelled force approximations verified on d54.")
