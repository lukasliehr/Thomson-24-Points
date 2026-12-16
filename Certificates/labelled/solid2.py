"""Area lower polynomials for 32 triangles and two decompositions of six convex squares."""
from solid import *
from pathlib import Path
import json
CONSTANT=Q('12.56637061437')
assert CONSTANT>4*(16*atan(Q(1,5),15)-4*atan(Q(1,239),6))
def exps(n):
    return [(i,j,k) for k in range(n+1) for i in range(n+1-k) for j in range((n-i-k)//2+1)]
@lru_cache(None)
def propose(t):
    c=json.loads(Path(__file__).with_name('lower%d.json'%int(t)).read_bytes())
    assert all(type(v)==int for v in c)
    return [(p,Q(v,10**13)) for p,v in zip(exps(7 if t else 6),c,strict=True)]
def allowance(t):return Q('0.000001') if t else Q('0.000012')
@lru_cache(None)
def fit(ind,t):
    l,r=Q('.54') if t else Q('-.356'),Q('.811')
    a,b,c=([u,v,w][(i+ind+1)%3] for i in range(3))
    x=times(1/Q('.271'),add(a,b,const(Q('-1.351'))))
    y=times(1/Q('.271'),add(a,times(-1,b)))
    z=times(1/(r-l),add(times(2,c),const(-l-r)))
    poly=add(*(times(vv,mul(*([x]*i+[y]*(2*j)+[z]*k))) for (i,j,k),vv in propose(t)))
    if not t:
        temp=add(a,b,const(Q('-1.48476')))
        poly=add(poly,times(-Q('.0018'),mul(temp,temp,temp,temp)))
    return add(poly,const(-allowance(t)))
@lru_cache(None)
def tri():return times(Q(-1,3),add(*(fit(i,True) for i in range(3))))
def rows(t):
    es=list(combinations(t,2))
    hits=[j in K[i] for i,j in es]
    if all(hits):return tri()
    if sum(hits)==2 and all(j in F[i] for i,j in es):return times(Q(-1,2),fit(hits.index(False),False))
    return {}
