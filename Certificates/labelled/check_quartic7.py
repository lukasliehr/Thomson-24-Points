"""Exact check of the two harmonic quartic identities and joint trilinear cut."""
from check_octet5 import basis,times,inner
from check_channels import check_expansion
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from framechannel import P
import triform, check_moment,quartic7
if not __debug__:raise RuntimeError('Assertions required')
def verify():
    check_moment.verify()
    V=basis(7)
    terms={(i,j):times(V[i],V[j]) for i,j in combinations_with_replacement(range(len(V)),2)}
    w=quartic7.w
    forms={}
    for k in (2,4,6,10):
        unit={}
        for y in basis(k):
            T={ij:inner(f,y)*(2-(ij[0]==ij[1])) for ij,f in terms.items()}
            a=(2*k+1)/(w[k]*inner(y,y))
            for ij,u in T.items():
                if not u:continue
                for rs,v in T.items():
                    if v:
                        h=tuple(sorted(ij+rs))
                        unit[h]=unit.get(h,0)+a*u*v
        forms[k]=unit
    for c in [{4:1,2:Q(-11,38),6:Q(15,26),0:-Q(572,4845)},
              {6:1,4:Q(349622,296085),10:Q(16445,59217),0:-Q(342056,1480425)}]:
        out={}
        for k,m in c.items():
            if k:
                for e,v in forms[k].items():out[e]=out.get(e,0)+m*v
        for i,j in product(range(len(V)),repeat=2):
            h=tuple(sorted((i,i,j,j)))
            out[h]=out.get(h,0)+c[0]*15**2*inner(V[i],V[i])*inner(V[j],V[j])
        assert not any(out.values())
    quartic7.verify_budget()
    tri={}
    for k,c in quartic7.coeff.items():
        _,z=triform.projected(k,7,7)
        for e,v in z.items():tri[e]=tri.get(e,0)-c*v
    check_expansion(quartic7,{n:quartic7.K*v for n,v in P(7).items()},tri)
    print('PASS. Two rational quartic identities and degree-ten trilinear inequality.')
if __name__=='__main__':verify()
