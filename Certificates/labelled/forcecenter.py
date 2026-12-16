"""Centered projections of the stationarity condition on selected labels."""
from forcecond import (Q, Path, isqrt, json, lru_cache, SimpleNamespace, cent, limits, records,
                       domain, DEN, compose, padd, pmul, positive, radial, other)
sets = ((8,12,16), (6,9,11,13,14,17,19,20,23), (13,19))
raw = json.loads(Path(__file__).with_suffix(".json").read_bytes())


@lru_cache(None)
def fit(label,lo,hi):
    if label!=cent[0,1]:
        return other(1,label,lo,hi)
    assert list(map(len,raw))==[8,9]
    assert all(type(v)==int for poly in raw for v in poly)
    p,q=(tuple(Q(v,DEN) for v in poly) for poly in raw)
    for sign in (-1,1):
        poly=padd(q,[sign*v for v in p])
        positive([-Q(sign),Q(0),Q(0)]+compose(poly,radial),lo,hi)
    return p,q


@lru_cache(None)
def term(u,v,w,a,l,h,b,r,s):
    p,q=fit(a,l,h)
    f,g=fit(b,r,s)
    B=max(abs(r-b),abs(s-b))
    assert B>0 and b!=cent[0,1]
    d=Q(".08") if b>Q(".60") else Q(".25")
    t=[-b,Q(1)]
    h0=[v/B for v in t]
    if a==cent[0,1]:
        x=padd([d/2],[v/(2*d) for v in pmul(t,t)])
    else:
        x=[B]
    out={}
    def add(i,j,k,y):
        e=[0,0,0]
        e[u],e[v],e[w]=i,j,k
        e=tuple(e)
        out[e]=out.get(e,0)+y
    self_term=padd(pmul(pmul(h0,f),[Q(1),Q(0),Q(-1)]),g)
    for i,y in enumerate(self_term):add(0,i,0,y/22)
    for i,y in enumerate(q):
        for j,z in enumerate(x):
            add(i,j,0,y*z/B)
    for i,y in enumerate(p):
        for j,z in enumerate(h0):
            add(i,j,1,y*z)
            add(i+1,j+1,0,-y*z)
    assert all(sum(e)<=10 for e in out)
    return tuple(out.items())


@lru_cache(None)
def source(index):
    labels=sets[index]
    def rows(t):
        out={}
        for k,(u,v,w,a,b) in records(t):
            if k not in labels:continue
            for e,x in term(u,v,w,cent[a],*limits[a],cent[b],*limits[b]):
                out[e]=out.get(e,0)+x
        return out
    return SimpleNamespace(rows=rows,CONSTANT=Q(0),domain=domain)


if __name__=="__main__":
    from itertools import combinations
    for i in range(len(sets)):
        print(i, sum(bool(source(i).rows(t)) for t in combinations(range(24),3)))
