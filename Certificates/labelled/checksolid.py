"""Rigorous solid-angle lower inequality on triangles and convex square corners."""
import sys
from pathlib import Path
from fractions import Fraction
from itertools import product
from solid2 import propose,allowance
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'dimer'/'proof'))
from check import X,Y,Z,Q,one,test_box
if not __debug__:raise RuntimeError('Assertions required')
def rat(x):return Q(int(x.numerator),int(x.denominator))
def run(t,exe):
    l=Q(54,100) if t else -Q(356,1000);r=Q(811,1000)
    u=Q(54,100)+Q(271,1000)*X;v=Q(54,100)+Q(271,1000)*Y;w=l+(r-l)*Z
    det=1+2*u*v*w-u*u-v*v-w*w
    C=(one+u)*(one+v)*(one+w)
    a=X+Y-1;b=X-Y;c=2*Z-1
    P=sum(rat(x)*a**i*b**(2*j)*c**k for (i,j,k),x in propose(t))-rat(allowance(t))
    if not t:P-=Q(18,10000)*(u+v-Q(148476,100000))**4
    # cos(phi) in [-.897,.758] on a convex square by the corner tests.
    F=det if t else Q(897,1000)**2*(1-u*u)*(1-v*v)-(w-u*v)**2
    for A in [Q(54,100),Q(811,1000)]:
        for B in [Q(54,100),Q(811,1000)]:
            assert (r-A*B)**2<Q(758,1000)**2*(1-A*A)*(1-B*B)
    # A polynomial V approximating the squared area. No accuracy assumption is used.
    scale=Q(10) if t else Q(9)
    z=one-((1+u+v+w)**2+Q(2,3)*det)/scale
    V=4*det*sum(z**i for i in range(4 if t else 5))/scale
    # cos(P)>=1-P²/2+P⁴/24-P⁶/720. For 0<=s=P²<=4, the product
    # (1/2-s/24+s²/720) (1+s/12+s²/240) = 1/2 + s³(s-10)/172800.
    for j,L in enumerate([4-P*P,det*(1+P*P/12+(2*V*P*P-V*V)/240)-C*P*P/2]):
        loss,n=test_box([int(t),j],L,F,exe)
        print('lower',int(t),'test',j,'loss',loss,'nodes',n,flush=True)
        assert not loss
if __name__=='__main__':
    for t in (True,False):run(t,root/'bounds'/'bern')
    print('PASS. Verified solid-angle lower polynomials.')
