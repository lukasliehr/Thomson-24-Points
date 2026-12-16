"""Sharp angular inequality for nonedges with only one common D-neighbor."""
from math import isqrt, factorial
from itertools import product
from fractions import Fraction as Q
D=10**8
b=811*D//1000
a=54*D//100
l=4112*D//10000
def charge(x,y,p,q,coef):
    # x..y short, p..q retained. The final multiplier is coef/100.
    def det(u,v):
        return D**3+2*b*u*v-D*(u*u+v*v+b*b)
    corner=list(product((x,y),(p,q)))
    csq=max(((D*b-u*v)**2*D**2)//((D*D-u*u)*(D*D-v*v)) for u,v in corner)
    C=isqrt(csq)+1
    assert C<=9*D//10
    R=isqrt(2*D*(D-C))
    angle=R+R**3//(24*D**2)+3*R**5//(640*D**4)
    num=b-D-y+p
    if num<0:
        Delta=min(det(u,v) for u,v in corner)
        root=isqrt(Delta*D)
    else:
        Delta=(D*D-x*x)*(D*D-p*p)-(D*b-y*q)**2
        root=isqrt(Delta)+1
    return angle+coef*num*D*D//(100*root)
def coshi(t):
    return sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(7))
def verify():
    if not __debug__:raise RuntimeError('Assertions required')
    assert (D+l)*(D-b)*4>(D+b)*(D-l)
    z=Q('.711')
    bound=1-z*z/2+z**4/24-z**6/720
    assert all((D*b-x*y)**2<bound**2*(D*D-x*x)*(D*D-y*y) for x,y in product((a,b),repeat=2))
    span=200000
    weak=list(range(l,a,span))+[a]
    strong=list(range(a,b,span))+[b]
    far=[77*D//100]+[i for i in strong if i>77*D//100]
    nn=0
    for i,j in zip(weak,weak[1:]):
        x=min(charge(i,j,p,q,34) for p,q in zip(far,far[1:]))
        y=min(charge(i,j,p,q,34) for p,q in zip(strong,strong[1:]))
        minimal=min(charge(i,j,p,q,22) for p,q in zip(strong,strong[1:]))
        assert 1000*(x+y)>1387*D and 1000*minimal>645*D
        nn+=len(far)+2*len(strong)-3
    # Maximum resulting product if at least one endpoint is below .77.
    U=Q('.77');V=Q('.811')
    C=coshi(Q('2.001'))
    assert C<0 and (U*V-Q('.486'))**2 < (1-U*U)*(1-V*V)*C**2
    assert V*V+(1-V*V)*coshi(Q('2.098')) < Q('.486')
    print(f'PASS. One common D-neighbor gives product below .486 with {nn} boxes.')
if __name__=='__main__':verify()

def remote():
    # A Q-ray in a Delaunay sector at Y. If the P ray is at least two
    # sectors away from either endpoint, the angle from P to Q must be large.
    span=200000
    weak=list(range(l,a,span))+[a]
    remote=list(range(487*D//1000,a,span))+[a]
    nn=0
    for i,j in zip(remote,remote[1:]):
        z=charge(i,j,a,b,0)
        x=min(charge(p,q,i,j,22) for p,q in zip(weak,weak[1:]))
        nn+=len(weak)
        for U,start,both in [(b,711,1290),(a,450,1161)]:
            # strong endpoint after >=2 full sectors, or weak endpoint
            # paired with its predecessor.
            spanlo=min(z+both*D//1000,x+(645+start)*D//1000)
            C=coshi(Q(spanlo,D))
            assert 0<spanlo<3*D and C<0
            assert (U*j-251*D*D//1000)**2 < C*C*(D*D-U*U)*(D*D-j*j),(i,j,U,spanlo)
    print(f'PASS. No common neighbor and t>=.251 forces remote products below .487 ({nn} boxes).')
if __name__=='__main__':remote()
