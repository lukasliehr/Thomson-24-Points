"""Exact harmonic projections of triple couplings."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
@lru_cache(None)
def P(k):
    return {k-2*j: Q((-1)**j*comb(k,j)*comb(2*k-2*j,k),2**k) for j in range(k//2+1)}
def expand(k,r):
    return {(i,j,l):a*b*c for i,a in P(k).items() for j,b in P(k).items() for l,c in P(r).items()}
def apply(poly,row,i):
    # axes (u,v,w) joining (x,h),(y,h),(x,y). row 0 projects x, row 1 y.
    out={}
    def add(a,b,c,value):
        if not value:return
        key=(b,a,c) if row else (a,b,c)
        out[key]=out.get(key,0)+value
    for (a,b,c),z in poly.items():
        if row:a,b=b,a
        add(a,b,c,z*(i*(i+1)-(a+c)*(a+c+1)))
        add(a-2,b,c,z*a*(a-1))
        add(a,b,c-2,z*c*(c-1))
        add(a-1,b+1,c-1,z*2*a*c)
    return {e:v for e,v in out.items() if v}
def project(poly,row,indices,d):
    for i in indices:
        if i==d:continue
        poly={e:v/(i*(i+1)-d*(d+1)) for e,v in apply(poly,row,i).items()}
    assert not apply(poly,row,d)
    return poly
def mul(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():out[i+j]=out.get(i+j,0)+x*y
    return out
def leg(poly):
    a=poly.copy();out={}
    while a:
        i=max(a)
        z=a[i]/P(i)[i]
        out[i]=z
        for j,w in P(i).items():
            a[j]=a.get(j,0)-z*w
            if a[j]==0:del a[j]
    return out
@lru_cache(None)
def channels(k,r):
    indices=list(range(abs(k-r),k+r+1,2))
    ans={}
    weights=leg(mul(P(k),P(r)))
    for d in indices:
        one=project(expand(k,r),0,indices,d)
        for e in indices:
            if e<d:
                ans[d,e]={(j,i,l):v for (i,j,l),v in ans[e,d].items()}
                continue
            ans[d,e]=project(one,1,indices,e)
            assert all(i+j+l<=2*k+r for i,j,l in ans[d,e])
    assert sum(weights.values())==1
    return indices,weights,ans

from types import SimpleNamespace
from itertools import permutations
from moment3 import C
@lru_cache(None)
def source(k,r,d,sign=1):
    """Project Y_k(x) tensor Y_r(x) to degree d in x and apply the frame bound."""
    assert 1<=k<=4 and r>=0 and 2*k+r<=10 and sign in (-1,1)
    if k==4:
        assert sign==1
        beta=Q(7,4)*(Q(24,7)+C[3])
    else:
        beta=Q(24,2*k+1)*sign+C[k]
    degrees,W,Z=channels(k,r)
    assert d in degrees
    z=Z[d,d]
    assert sum(z.values())==W[d]**2
    constant=24*(beta*W[d]-sign*sum(z.values()))
    poly={}
    for n,v in P(d).items():
        poly[n]=beta*W[d]*v
    out={}
    for key,v in z.items():
        for e in permutations(key):
            out[e]=out.get(e,0)-sign*v
        for a in key:
            n=sum(key)-a
            poly[n]=poly.get(n,0)-sign*v
    for axis in range(3):
        for n,v in poly.items():
            e=tuple(n if i==axis else 0 for i in range(3))
            out[e]=out.get(e,0)+v/11
    out={e:v for e,v in out.items() if v}
    assert max(map(sum,out))<=2*k+r
    return SimpleNamespace(CONSTANT=constant,rows=lambda t:out.copy())
