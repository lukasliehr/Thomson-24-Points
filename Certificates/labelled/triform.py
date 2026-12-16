"""Global trilinear harmonic cuts with two angular moments in a weighted mean."""
from fractions import Fraction as Q
from functools import lru_cache
from types import SimpleNamespace
from itertools import permutations
from math import isqrt
from framechannel import P,leg,mul,project

# (a,b,c), index of bounded factor, AM-GM parameter, sign
spec={
    'tri277': ((2,7,7),7,13, 1),
    'tri677': ((6,7,7),6,1, 1),
    'tri279': ((2,7,9),9,13,-1),
    'tri178': ((1,7,8),8,56,-1),
    'tri167': ((1,6,7),6,56, 1),
    'tri112': ((1,1,2),2,1, 1),
    'tri123': ((1,2,3),2,4, 1),
    'tri134': ((1,3,4),4,4, 1),
    'tri224': ((2,2,4),4,1, 1),
    'tri334': ((3,3,4),4,1, 1),
    'tri567': ((5,6,7),6,Q(14,5), 1),
    'tri233': ((2,3,3),2,1, 1),
    'tri477': ((4,7,7),4,1,-1),
}
TAGS=tuple(spec)

def projected(a,b,c):
    assert 0<=a<=b<=c<=10 and a+b+c<=20
    indices=range(a+b,abs(a-b)-1,-2)
    assert c in indices
    w=leg(mul(P(a),P(b)))[c]
    # Axes are x.y, y.z, x.z. Project in x only.
    z={(i,0,j):v*h for i,v in P(a).items() for j,h in P(b).items()}
    z=project(z,0,indices,c)
    assert sum(z.values())==w>0 and max(map(sum,z))<=(a+b+c)//2
    return w,{e:v/w for e,v in z.items()}

def B(n):
    from check_moment import U,h
    if n>=8:return Q(576)
    assert n>=1 and h[n]>0
    return (2*U-552*h[0]+24*sum(h[1:]))/h[n]

@lru_cache(None)
def source(tag):
    abc,f,p,s=spec[tag]
    assert p>0 and s in (-1,1)
    w,z=projected(*abc)
    a=list(abc);a.remove(f);i,j=a
    r=B(f)/w
    K=Q(1+isqrt(int(10**16*r)),10**8)
    assert K*K>=r
    L,R=K*p/2,K/(2*p)
    out={}
    def add(key,v):out[key]=out.get(key,0)+v
    for axis in range(3):
        def share(power,v):
            add(tuple(power if q==axis else 0 for q in range(3)),v/11)
        for k,v in P(i).items():share(k,L*v)
        for k,v in P(j).items():share(k,R*v)
        for e,v in z.items():
            for n in e:share(sum(e)-n,-s*v)
    for e,v in z.items():
        for r in permutations(e):add(r,-s*v)
    out={e:v for e,v in out.items() if v}
    assert max(map(sum,out))<=10
    return SimpleNamespace(CONSTANT=24*(L+R-s),rows=lambda t:out.copy())
