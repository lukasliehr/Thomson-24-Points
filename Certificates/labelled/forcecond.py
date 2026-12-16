"""Stationarity at a root projected toward the opposite square corner."""
from forcepoly import (Q, Path, isqrt, json, lru_cache, SimpleNamespace, cent, limits,
                       records, domain, DEN, compose, padd)
from univariate import pmul
from math import comb, lcm

raw = json.loads(Path(__file__).with_suffix(".json").read_bytes())
assert len(raw)==5
radial = [Q(1),Q(0),-Q(1,2)]


def positive(poly,lo,hi):
    """Integer Bernstein test on an outward chord interval."""
    scale=10**14
    a=isqrt(int((2-2*hi)*scale**2))
    b=1+isqrt(int((2-2*lo)*scale**2))
    assert 0<a<=b and Q(a*a,scale**2)<=2-2*hi and Q(b*b,scale**2)>=2-2*lo
    n=len(poly)-1
    shifted=compose(poly,[Q(a,scale),Q(b-a,scale)])
    assert not any(shifted[n+1:])
    shifted=shifted[:n+1]
    powers=[v/comb(n,j) for j,v in enumerate(shifted)]
    den=lcm(*(x.denominator for x in powers))
    q=[int(x*den) for x in powers]
    bc=[sum(q[j]*comb(k,j) for j in range(k+1)) for k in range(n+1)]
    def test(b,depth):
        if min(b)>0:return
        assert depth<48 and min(b[0],b[-1])>0
        left=[];right=[]
        for i in range(n+1):
            left.append(b[0]<<(n-i));right.append(b[-1]<<(n-i))
            b=[x+y for x,y in zip(b,b[1:])]
        test(left,depth+1)
        test(right[::-1],depth+1)
    test(bc,0)


@lru_cache(None)
def endpoint(m,sign):
    lo,hi=limits[0,1]
    x=[-(lo+hi)/(hi-lo),2/(hi-lo)]
    h=[Q(1)]
    old=x
    for _ in range(m):
        h,old=padd([2*v for v in pmul(h,x)],[-v for v in old]),h
    h=[sign*v for v in h]
    row=raw[m]['diag'][int(sign>0)]
    assert len(row)==11 and all(type(v)==int for v in row)
    y=tuple(Q(v,DEN) for v in row)
    beta=pmul(h,[Q(1,2),Q(1,2)])
    positive(padd([Q(0)]+compose(y,radial),[-v for v in compose(beta,radial)]),lo,hi)
    return tuple(h),y


@lru_cache(None)
def other(m,label,lo,hi):
    row=raw[m][str(label)]
    assert list(map(len,row))==[9-m,11]
    assert all(type(v)==int for poly in row for v in poly)
    p,q=(tuple(Q(v,DEN) for v in poly) for poly in row)
    for sign in (-1,1):
        poly=padd(q,[sign*v for v in p])
        positive([-Q(sign),Q(0),Q(0)]+compose(poly,radial),lo,hi)
    return p,q


@lru_cache(None)
def term(m,sign,u,v,w,label,lo,hi):
    p,q=other(m,label,lo,hi)
    h,y=endpoint(m,sign)
    out={}
    def add(i,j,k,x):
        d=[0,0,0]
        d[u],d[v],d[w]=i,j,k
        k=tuple(d)
        out[k]=out.get(k,0)+x
    for i,x in enumerate(q):add(i,0,0,x)
    for j,x in enumerate(y):add(0,j,0,x/22)
    for i,x in enumerate(p):
        for j,z in enumerate(h):
            add(i,j,1,x*z)
            add(i+1,j+1,0,-x*z)
    return tuple(out.items())


@lru_cache(None)
def source(index):
    assert type(index)==int and 0<=index<=9
    m,sign=index//2,(-1 if index%2==0 else 1)
    def rows(t):
        out={}
        for k,(u,v,w,a,b) in records(t):
            if k!=1:continue
            assert limits[b]==limits[0,1] and cent[b]==cent[0,1]
            for e,x in term(m,sign,u,v,w,cent[a],*limits[a]):
                out[e]=out.get(e,0)+x
        return out
    return SimpleNamespace(rows=rows,CONSTANT=Q(0),domain=domain)


if __name__=="__main__":
    from itertools import combinations
    for index in range(10):
        p=source(index)
        assert max(sum(k) for t in combinations(range(24),3) for k in p.rows(t))<=10
        print("PASS. Conditional cut",index)
