"""Joint degree-two, four, six projection bound for the seventh harmonic sum."""
from fractions import Fraction as Q
from framechannel import P,leg,mul,project
from itertools import permutations
from check_moment import U,h

K=Q(3784,1000)
coeff={2:Q(23,10),4:Q(-16,10),6:Q(1)}
w=leg(mul(P(7),P(7)))
def verify_budget():
    t0=w[6]*h[6]
    t=coeff[2]**2*t0/(w[2]*h[2])
    u=coeff[4]**2*t0/(w[4]*h[4])
    b=1+t*Q(38,11)*Q(15,26)
    assert b*Q(349622,296085)>=u+t*Q(38,11)
    lim=b*Q(342056,1480425)-t*Q(38,11)*Q(572,4845)
    excess=2*U-552*h[0]+24*sum(h[1:])
    assert K>0 and K*K*t0>=lim*excess
verify_budget()

def make():
    raw={(i,0,j):v*z for i,v in P(7).items() for j,z in P(7).items()}
    q={}
    for d,c in coeff.items():
        poly=project(raw,0,range(14,-1,-2),d)
        assert sum(poly.values())==w[d]>0
        for e,v in poly.items():
            q[e]=q.get(e,0)-c*v/w[d]
    assert max(map(sum,q))<=10
    tbl={}
    def add(key,v):tbl[key]=tbl.get(key,0)+v
    for axis in range(3):
        def share(n,v):add(tuple(n if i==axis else 0 for i in range(3)),v/11)
        for n,v in P(7).items():share(n,v*K)
        for e,v in q.items():
            for n in e:share(sum(e)-n,v)
    for e,v in q.items():
        for key in permutations(e):add(key,v)
    return 24*(K+sum(q.values())),{e:v for e,v in tbl.items() if v}
CONSTANT,terms=make()
def rows(t):return terms.copy()
