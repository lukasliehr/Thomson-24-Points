"""Direct integer Bernstein coefficients for the N=24 chord comparisons."""
from fractions import Fraction as Q
import json
from math import comb, factorial, isqrt, lcm

if not __debug__:
    raise RuntimeError("Enable assertions")

PASS_PARAMETERS = ((104, 5), (110, 5), (112, 6), (96, 6), (126, 6))
EDGE = Q(".4112"), Q(".811")
INDIVIDUAL = ((Q(-1), Q(".251")), (Q("-.662"), Q(".486")),
              (Q("-.501"), Q(".54")), (Q("-.501"), Q(".4866")), EDGE)
SCALE = 10**9
N = 13


def shared_domains():
    a, b = EDGE
    bounds = [(Q(-1), Q(".268"))]
    for m in range(1, 8):
        lower = 2*m*a*a/(1+(m-1)*b)-1
        bounds.append((lower, Q(".514") if m == 1 else Q(".54")))
    return tuple(bounds) + (EDGE,)


def parameters(cap):
    data = json.loads((cap/"bulk"/"val.1.json").read_bytes())
    for name in ("F", "H"):
        assert len(data[name]) == 7 and all(type(z) is int for z in data[name])
    return data


def chord_polynomials(F, weight):
    """Ascending powers of r. Each polynomial includes the chord denominator."""
    assert len(F) == 7 and weight >= 0
    P = [[Q(0)]*(N+1) for _ in range(7)]
    P[0][0] = Q(1)
    # P_k(1-2x) = sum (-1)^j C(k,j) C(k+j,j) x^j, with x=r^2/4.
    for k in range(1, 7):
        for j in range(k+1):
            P[k][2*j+1] = Q(-2*(-1)**j*comb(k,j)*comb(k+j,j), 4**j)
    # T_j(x) = sum C(j,2z) x^(j-2z) (x^2-1)^z.
    # Substitute x=(39-50r^2)/21 and multiply by the chord.
    for j,c in enumerate(F):
        for z in range(j//2+1):
            for m in range(z+1):
                power = j-2*m
                fac = comb(j,2*z)*comb(z,m)*(-1)**m
                for a in range(power+1):
                    P[0][2*a+1] += (Q(c,10**12)*weight*fac*comb(power,a)
                                     *Q(39,21)**(power-a)*Q(-50,21)**a)
    return P


def segment_rows(lo, hi, P, depth, bits):
    """Compute each segment directly. No repeated midpoint interpolation."""
    assert -1 <= lo < hi < 1
    A = isqrt(int((2-2*hi)*SCALE**2))
    B = isqrt(int((2-2*lo)*SCALE**2))+1
    assert 0 < A < B and A*A <= (2-2*hi)*SCALE**2 and (2-2*lo)*SCALE**2 <= B*B
    parts = 1 << depth
    d, h = SCALE*parts, B-A
    D = lcm(*(x.denominator for p in P for x in p))
    coeff = [[int(x*D)*d**(N-i) for i,x in enumerate(p)] for p in P]
    K = factorial(N)
    for sub in range(parts):
        # The chord runs from L/d to (L+h)/d on this segment.
        L = A*parts+sub*h
        # The common scale on the degree-N Bernstein coefficients is K*D*d^N.
        C = [[sum(p[j]*comb(j,k)*L**(j-k) for j in range(k,N+1))
              *h**k*(K//comb(N,k)) for k in range(N+1)] for p in coeff]
        for i in range(N+1):
            terms = [sum(comb(i,k)*p[k] for k in range(i+1)) for p in C]
            # Chord coefficient at i is (N L + i h)/(N d). Use signed floor.
            den = K*D*d**(N-1)*(N*L+i*h)
            yield tuple(((v*N) << bits)//den for v in terms)


def table(F, weight, depth, individual):
    domains = INDIVIDUAL if individual else shared_domains()
    bits = 26 if individual else 23
    plain = chord_polynomials(F, Q(0))
    edge = chord_polynomials(F, weight)
    out = []
    for lo,hi in domains:
        P = edge if (lo,hi) == EDGE else plain
        out.extend(segment_rows(lo, hi, P, depth, bits))
    assert len(out) == len(domains)*(N+1)*(1 << depth)
    if individual:
        assert all(abs(v) <= 1 << 28 for row in out for v in row)
    else:
        assert all(abs(v) < 1 << 26 for row in out for v in row)
    return out
