"""Upper-area inequality valid on the snub side domains. Exact rational coefficients."""
from config import K,F,pairs,cent,combinations,Q
from math import isqrt
from functools import lru_cache

# 2 atan(r) <= 2 atan(a)+2(r-a)/(1+a^2).
# The odd Taylor polynomial through x^25 rounds atan(a) up.
# Use an exact lower bound on 4*pi from the Machin identity.
def atan(x,n):return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(n))
CONSTANT=Q('-12.56637061425')
assert CONSTANT > -4*(16*atan(Q(1,5),16)-4*atan(Q(1,239),5))
Z=(0,0,0)
def const(c):return {Z:Q(c)}
def mul(*p):
    r=const(1)
    for t in p:
        s={}
        for a,u in r.items():
            for b,v in t.items():
                k=tuple(i+j for i,j in zip(a,b))
                s[k]=s.get(k,Q(0))+u*v
        r=s
    return r
def add(*p):
    s={}
    for t in p:
        for i,v in t.items():s[i]=s.get(i,Q(0))+v
    return s
def times(n,a):return {k:n*v for k,v in a.items()}
def small(x):return Q(round(10**6*x),10**6)
u,v,w=[{tuple(int(i==j) for j in range(3)):Q(1)} for i in range(3)]
det=add(const(1),times(2,mul(u,v,w)),*[times(-1,mul(x,x)) for x in [u,v,w]])
s=add(const(1),u,v,w)
@lru_cache(None)
def poly(x,y,z,half):
    # At least two products >=.54. The third is >=4*.54^2/1.811-1 > -.356.
    qmin=Q('1.724') if half else Q('2.62')
    qmax=Q('3.433')
    h=Q('.7084')
    assert 4*Q('.54')**2/Q('1.811')-1>Q('-.356')
    d=Q(isqrt(int(10**12*(1+2*x*y*z-x*x-y*y-z*z))),10**6)
    q=small(1+x+y+z)
    a=small(d/q)
    assert 0<d<h and 0<a<1 and qmin<=q<=qmax
    r=add(const(1),times(-1/q,s))
    # 1/s = (1+r+...+r^5)/q + r^6/s.
    inv=const(1/qmin)
    for _ in range(6):inv=add(const(1/q),mul(r,inv))
    # Exact tangent loss is (det-d^2)^2/(2d*(sqrt(det)+d)^2*s).
    err=add(det,const(-d*d))
    top=add(times(1/(2*d),mul(add(det,const(d*d)),inv)),times(-1/(2*d*(h+d)**2*qmax),mul(err,err)))
    p=add(const(2*atan(a,13)),times(2/(1+a*a),add(top,const(-a))))
    if half:p=times(Q(1,2),p)
    assert max(map(sum,p))<=9
    # Pay for all coefficient rounding on |u|,|v|,|w|<=1.
    unit=10**16
    out={k:Q(round(v*unit),unit) for k,v in p.items()}
    out[Z]+=Q(len(p),unit)
    return out
def rows(t):
    es=list(combinations(t,2))
    hits=sum(j in K[i] for i,j in es)
    if hits==3:return poly(*(cent[e] for e in es),False)
    if hits==2 and all(j in F[i] for i,j in es):return poly(*(cent[e] for e in es),True)
    return {}
if __name__=='__main__':
    from collections import Counter
    t=list(combinations(range(24),3))
    print(Counter(len(rows(k)) for k in t))
    assert sum(bool(rows(k)) for k in t)==56
    G=CONSTANT
    for k in t:
        x,y,z=[cent[e] for e in combinations(k,2)]
        G+=sum(a*x**i*y**j*z**l for (i,j,l),a in rows(k).items())
    assert 0<G<Q('0.000000001')
    print('PASS. Solid angle upper inequality at rounded reference, excess',float(G))
