"""Independent dyadic proof of the face inequality. Standard library only."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
from controls import parameters, EDGE

S = 2**88


class Interval:
    """[lo/S, hi/S] with exact Python integer endpoints."""
    __slots__ = ("lo","hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert type(self.lo) is int and type(self.hi) is int and self.lo<=self.hi

    def __add__(x,y):
        if type(y) is int:
            return Interval(x.lo+y*S,x.hi+y*S)
        return Interval(x.lo+y.lo,x.hi+y.hi)

    __radd__ = __add__

    def __neg__(x):
        return Interval(-x.hi,-x.lo)

    def __sub__(x,y):
        return x+(-y)

    def __rsub__(x,y):
        return y+(-x)

    def __mul__(x,y):
        if type(y) is int:
            return Interval(min(x.lo*y,x.hi*y),max(x.lo*y,x.hi*y))
        v = (x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi)
        return Interval(min(v)//S,-((-max(v))//S))

    __rmul__ = __mul__

    def inv(x):
        assert x.lo>0
        return Interval(S*S//x.hi,-((-S*S)//x.lo))

    def sqrt(x):
        assert x.lo>0
        return Interval(isqrt(x.lo*S),isqrt(x.hi*S)+1)

    def mag(x):
        return Interval(max(abs(x.lo),abs(x.hi)))


def enc(x,y=None):
    if y is None:
        y = x
    return Interval((S*x)//1,-((-S*y)//1))


def polynomial(coefficients):
    # Explicit monomial coefficients of the first seven Chebyshev polynomials.
    raw = [(1,), (0,1), (-1,0,2), (0,-3,0,4), (1,0,-8,0,8),
           (0,5,0,-20,0,16), (-1,0,18,0,-48,0,32)]
    return [sum(Q(coefficients[j]*raw[j][k],10**12) for j in range(k,7))
            for k in range(7)]


def derivative(p):
    return [Q(i*100,21)*x for i,x in enumerate(p) if i]


def evaluate(p,u):
    y = (100*u-61)/21
    return enc(sum(v*y**i for i,v in enumerate(p)))


def bounds(p,l,h):
    """Enclose every value via exact Bernstein control points on [l,h]."""
    n = len(p)-1
    a,b = (100*l-61)/21, (h-l)*100/21
    c = [sum(comb(j,i)*p[j]*a**(j-i) for j in range(i,n+1))*b**i/comb(n,i)
         for i in range(n+1)]
    values = [sum(comb(k,i)*c[i] for i in range(k+1)) for k in range(n+1)]
    return enc(min(values),max(values))


def arctan_series(x,n):
    return sum(Q((-1)**i,2*i+1)*x**(2*i+1) for i in range(n))


# Machin's identity. Fifteen terms overestimate, four terms underestimate.
PI_OVER_11 = enc((16*arctan_series(Q(1,5),15)-4*arctan_series(Q(1,239),4))/11)
ATAN = [enc(Q((-1)**i,2*i+1)) for i in range(20)]


def atan_lower(t):
    # Only the lower endpoint of the returned enclosure is used as a bound.
    assert 0<t.lo<=t.hi<S
    u = Interval(t.lo)
    v = u*u
    r = Interval(0)
    for c in reversed(ATAN):
        r = r*v+c
    return r*u


def det(z):
    x,y,v = z
    return 1+2*x*y*v-x*x-y*y-v*v


def center(m,f,h):
    d = det(m).sqrt()
    y = d*(1+sum(m)).inv()
    e = [1+m[i]-m[i-1]-m[i-2] for i in range(3)]
    return 2*atan_lower(y)-PI_OVER_11-sum(f)-sum(w*q for w,q in zip(e,h))*d.inv()


def verify(data):
    F,H = polynomial(data["F"]),polynomial(data["H"])
    a,b = EDGE
    c = Q(".54")

    @lru_cache(None)
    def axis(l,h):
        m = (l+h)/2
        return (enc(l,h),enc(m),enc((h-l)/2),evaluate(F,m),evaluate(H,m),
                bounds(derivative(F),l,h),bounds(H,l,h),bounds(derivative(H),l,h))

    def check_h(l,h):
        if bounds(H,l,h).lo>0:
            return 1
        assert h-l>Q(1,10**11)
        t = (h+l)/2
        return check_h(l,t)+check_h(t,h)

    print("Positive H intervals",check_h(a,b))
    queue = [[(a,b),(c,b),(c,b)]]
    count = height = leaves = 0
    minimum = S
    while queue:
        count += 1
        (l1,h1),(l2,h2),(l3,h3) = queue.pop()
        # The inequality is symmetric and at most one edge is below c.
        l2 = max(l2,l1)
        l3 = max(l2,l3)
        h2 = min(h2,h3)
        h1 = min(h1,h2)
        if min(h1-l1,h2-l2,h3-l3)<0:
            continue
        z = [(l1,h1),(l2,h2),(l3,h3)]
        X,M,W,F0,H0,Fp,Hx,Hp = zip(*(axis(*q) for q in z))
        x,y,v = X
        D = det(X)
        if (184*D-882*(1-x)*(1-y)*(1-v)).hi<0:
            height += 1
            continue
        if D.lo>0:
            E = [1+X[i]-X[i-1]-X[i-2] for i in range(3)]
            R = sum(p*q for p,q in zip(E,Hx))
            s = D.sqrt().inv()
            G = []
            for i in range(3):
                p = X[i-2]*X[i-1]-X[i]
                q = Hx[i]-Hx[i-1]-Hx[i-2]+Hp[i]*E[i]
                G.append(-Fp[i]+s*(-E[i]*(1+X[i]).inv()-q+R*p*D.inv()))
            lower = center(M,F0,H0)-sum(q.mag()*r for q,r in zip(G,W))
            if lower.lo>0:
                leaves += 1
                minimum = min(minimum,lower.lo)
                continue
        ix = max(range(3),key=lambda j:z[j][1]-z[j][0])
        l,h = z[ix]
        assert h-l>Q(1,10**12)
        m = (l+h)/2
        for seg in [(l,m),(m,h)]:
            queue.append(z[:ix]+[seg]+z[ix+1:])
    assert leaves>0 and minimum>0
    print("Nodes",count,"height discards",height,"positive leaves",leaves)
    print("PASS. Face slack at least",Q(minimum,S))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap",type=Path,help="Extracted CAP directory")
    verify(parameters(parser.parse_args().cap))
