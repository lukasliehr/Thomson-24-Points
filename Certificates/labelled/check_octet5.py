"""Verify the quartic projector bound using rational spherical integrals."""
from fractions import Fraction as Q
from math import comb,factorial
from functools import lru_cache
from itertools import product,combinations_with_replacement,combinations
from framechannel import P,leg,mul
import octet5 as octet
import check_moment as mc
if not __debug__:raise RuntimeError('Assertions required')
def harmonic(k,m):
    r=abs(m)
    # Associated Legendre polynomial times cos(m phi) or sin(m phi).
    return {(r-j,j,p-r):comb(r,j)*(-1)**(j//2)*v*(factorial(p)//factorial(p-r))
            for j in range(int(m<0),r+1,2) for p,v in P(k).items() if p>=r}
def times(F,G):
    z={}
    for (a,b,c),u in F.items():
        for (i,j,k),v in G.items():
            e=(a+i,b+j,c+k)
            z[e]=z.get(e,0)+u*v
    return {k:v for k,v in z.items() if v}
def oddfactor(n):
    z=1
    for i in range(n,0,-2):z*=i
    return z
@lru_cache(None)
def mean(a,b,c):
    if (a|b|c)&1:return Q(0)
    return Q(oddfactor(a-1)*oddfactor(b-1)*oddfactor(c-1),oddfactor(a+b+c+1))
def inner(F,G):return sum(u*mean(*e) for e,u in times(F,G).items())
def basis(k):
    V=[harmonic(k,m) for m in range(-k,k+1)]
    assert all(inner(x,x)>0 for x in V)
    assert all(inner(x,y)==0 for x,y in combinations(V,2))
    return V
def verify():
    mc.verify()
    V=basis(5)
    F={(i,j):times(V[i],V[j]) for i,j in product(range(11),repeat=2)}
    w=leg(mul(P(5),P(5)))
    # Form projection norm squared as a quartic in the 11 coefficients.
    qq={}
    for k,mult in [(6,Q(1)),(2,Q(143,170))]:
        for y in basis(k):
            T={ij:inner(f,y) for ij,f in F.items()}
            a=mult*(2*k+1)/(w[k]*inner(y,y))
            for ij,u in T.items():
                if not u:continue
                for rs,v in T.items():
                    if v:
                        h=tuple(sorted(ij+rs))
                        qq[h]=qq.get(h,0)+a*u*v
    for i,j in product(range(11),repeat=2):
        h=tuple(sorted((i,i,j,j)))
        qq[h]=qq.get(h,0)-Q(45,187)*11**2*inner(V[i],V[i])*inner(V[j],V[j])
    assert not any(qq.values())
    print('PASS. Quartic identity and degree-six projection bound for degree-five tensor squares.')
if __name__=='__main__':verify()
