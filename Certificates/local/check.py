#!/usr/bin/env python3
"""Thomson N=24 candidate and local comparison. Python standard library only."""
from itertools import permutations, product, combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Closed integer balls [m-r,m+r]/S. Every operation rounds outwards.
S = 10**135


class Ball:
    __slots__ = ("m", "r")

    def __init__(self, m, r=0):
        self.m, self.r = m, r

    def __add__(x, y):
        if isinstance(y, int):
            return Ball(x.m + y*S, x.r)
        return Ball(x.m + y.m, x.r + y.r)

    __radd__ = __add__

    def __neg__(x):
        return Ball(-x.m, x.r)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if isinstance(y, int):
            return Ball(x.m*y, x.r*abs(y))
        e = (abs(x.m)+x.r)*y.r + abs(y.m)*x.r
        return Ball(x.m*y.m//S, e//S+2)

    __rmul__ = __mul__

    def inv(x):
        assert x.m > x.r
        return enclose(S*S//(x.m+x.r), S*S//(x.m-x.r)+1)

    def sqrt(x):
        assert x.m >= x.r
        return enclose(isqrt((x.m-x.r)*S), isqrt((x.m+x.r)*S)+1)

    def __gt__(x, y):
        z = x-y
        return z.m > z.r


def enclose(lo, hi):
    assert lo <= hi
    return Ball((lo+hi)//2, (hi-lo+1)//2)


def dec(s):
    """Exact decimal constant."""
    a, _, b = s.partition(".")
    assert len(b) <= 135
    return Ball(int(a+b)*(S//10**len(b)))


def floor_at(x, n):
    t = 10**n
    q = (x.m-x.r)*t//S
    assert q*S < (x.m-x.r)*t and (x.m+x.r)*t < (q+1)*S
    return str(q//t)+"."+str(q%t).zfill(n)


zero, one, half = dec("0"), dec("1"), dec(".5")


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]


def unit(x):
    a = dot(x, x).sqrt().inv()
    return [v*a for v in x]


def transpose(A):
    return list(zip(*A))


def zeros(n):
    return [[zero]*n for _ in range(n)]


def matmul(A, B):
    # For each dot product bound the error using the maximum operand radii.
    def prepare(x):
        m = [a.m for a in x]
        return m, sum(map(abs, m)), max(a.r for a in x)

    cols = list(map(prepare, transpose(B)))
    out = []
    for a, u, r in map(prepare, A):
        row = []
        for b, v, s in cols:
            assert len(a) == len(b)
            m = sum(x*y for x, y in zip(a, b))
            row.append(Ball(m//S, ((u+len(a)*r)*s+v*r)//S+2))
        out.append(row)
    return out


def positive(A, shift=zero, invert=False):
    """Check A-shift I by interval LDL^T on its lower triangle."""
    n = len(A)
    assert all(len(a) == n for a in A)
    L = [list(a) for a in A]
    d = []
    for i in range(n):
        diag = L[i][i]-shift
        assert diag > 0, ("pivot", i)
        d.append(diag.inv())
        for j in range(i+1, n):
            c = L[j][i]*d[i]
            for k in range(i+1, j+1):
                L[j][k] -= c*L[k][i]
        for j in range(i+1, n):
            L[j][i] *= d[i]
    if invert:
        T = zeros(n)
        for i in range(n):
            T[i][i] = one
            for j in range(i):
                T[i][j] = -sum(L[i][k]*T[k][j] for k in range(j, i))
        return matmul(transpose(T), [[a*d[i] for a in row] for i, row in enumerate(T)])


# Encode g by signed column numbers, starting at 1.
def act(g, x):
    return [x[k-1] if k > 0 else -x[-1-k] for k in g]


def octahedral():
    for p in permutations((1, 2, 3)):
        inv = sum(p[i] > p[j] for i, j in combinations(range(3), 2))
        for s in product((1, -1), repeat=3):
            if (-1)**inv*s[0]*s[1]*s[2] == 1:
                yield [a*b for a, b in zip(p, s)]


O = list(octahedral())
assert len(O) == 24 and O[0] == [1, 2, 3]


def reduced(b, c):
    """Value, two derivatives and Hessian of the orbit energy divided by 12."""
    v = [one, b, c]
    rinv = dot(v, v).inv()
    E, grad, H = zero, [zero]*2, zeros(2)
    for g in O[1:]:
        w = act(g, v)
        gi = next(h for h in O if act(g, h) == O[0])
        wt = act(gi, v)
        t = dot(v, w)*rinv
        h = (2-2*t).sqrt().inv()
        a = h*h*h
        E += h
        dt = [(w[i]+wt[i]-2*t*v[i])*rinv for i in (1, 2)]
        for i in (1, 2):
            grad[i-1] += a*dt[i-1]
            for j in (1, 2):
                gij = (g[i] == j+1)-(g[i] == -j-1)
                gji = (g[j] == i+1)-(g[j] == -i-1)
                ddt = (gij+gji-2*t*(i == j)-2*v[i]*dt[j-1]-2*v[j]*dt[i-1])*rinv
                H[i-1][j-1] += a*(ddt+3*h*h*dt[i-1]*dt[j-1])
    return E, grad, H


def candidate():
    b0 = dec(".5124883051913102340046457412108865422561294201098534949243530068810839029252345622222133800395126127567613944361")
    c0 = dec(".2904681240120414677141352658121237448168988075888272239904145263153759301498659254680705944835588151628958267675")
    b = Ball(b0.m, S//10**106)
    c = Ball(c0.m, S//10**106)
    assert b > dec(".512") and dec(".513") > b
    assert c > dec(".290") and dec(".291") > c
    _, grad, _ = reduced(b0, c0)
    assert all(abs(q.m)+q.r < S//10**108 for q in grad)
    _, _, H = reduced(Ball(dec(".5125").m, S//2000), Ball(dec(".2905").m, S//2000))
    positive(H, one)
    E = reduced(b, c)[0]*12
    print("Stationary orbit. Each displayed floor has error in (0,10^-100).")
    for name, value in (("b", b), ("c", c), ("E", E)):
        print(name, floor_at(value, 100))
    assert dec("223.347074051805106") > E
    x = unit([one, b, c])
    a = unit([-b, one, zero])
    frame = [a, cross(x, a), x]
    return [[act(g, v) for v in frame] for g in O]


def geometry(F):
    x = [f[2] for f in F]
    t = [dot(x[0], row) for row in x[1:]]
    lo = [".74238", ".70661", ".69828", ".48476", ".23629"]
    groups = [[j+1 for j, v in enumerate(t) if v > dec(q) and dec(q)+dec(".00001") > v] for q in lo]
    assert [len(g) for g in groups] == [2, 2, 1, 1, 1]
    for g, h in groups[:2]:
        assert act(O[g], O[h]) == O[0]
    covered = set(sum(groups, []))
    assert all(j+1 in covered or dec(".23629") > v for j, v in enumerate(t))
    assert all(dec(".743") > v for v in t)
    det = dot(x[0], cross(x[groups[2][0]], x[groups[3][0]]))
    assert det*det > dec(".0001")
    print("Symmetry and convex hull. Proper octahedral, 60 edges, 6 squares, 32 triangles.")


m = 72
idx = range(m)
radius = dec(".145")
gram_radius = dec(".409")
charge = dec(".63")


def derivatives(F):
    H = zeros(m)
    C = [zeros(m) for _ in idx]
    remainders = []
    top = dec("3.27")
    assert 4*charge*(1+top) > top*top
    for i, j in combinations(range(24), 2):
        G = [[dot(a, b) for b in F[j]] for a in F[i]]
        s = G[2][2]
        u2 = 2-2*s
        e = u2.inv()
        a = e.sqrt()*e
        b = a*e
        w = [3*i+k for k in range(3)] + [3*j+k for k in range(3)]
        L = [G[0][2], G[1][2], zero, G[2][0], G[2][1], zero]
        assert (top-3)*(top-3)*u2*u2 > radius*radius*dot(L, L)
        Q, V = zeros(6), zeros(6)
        for k in range(6):
            Q[k][k] = -s*half
        for k, l in product(range(3), repeat=2):
            Q[k][3+l] = Q[3+l][k] = G[k][l]*half
        for k, p in enumerate(w):
            for l, q in enumerate(w):
                ll = L[k]*L[l]
                H[p][q] += a*Q[k][l]+3*half*b*ll
                V[k][l] = Q[k][l]-e*ll
                term = b*(3*Q[k][l]+5*half*e*ll)
                for t, z in enumerate(w):
                    C[z][p][q] += L[t]*term
        remainders.append((w, charge*b, V))
    for p in idx:
        if p%3 != 2:
            for q in idx:
                C[p][q][q] -= H[3*(q//3)+2][p]
    third = dec("3").inv()
    roots = [[[third*(C[i][j][k]+C[j][k][i]+C[k][i][j])
               for k in idx] for j in idx] for i in range(3)]
    W = [cross(f[2], v) for f in F for v in f]
    B = [[(H[i][j] if i%3 != 2 and j%3 != 2 else one*(8*(i == j)))+5*dot(W[i], W[j])
          for j in idx] for i in idx]
    M = [[8*(i == j)-H[3*i+2][3*j+2] for j in range(24)] for i in range(24)]
    return B, M, roots, remainders


def quartic(M, pairs, h):
    positive(M)
    N = [[dec(".25")*M[i//3][j//3]*h[i][j] for j in idx] for i in idx]
    for w, c, V in pairs:
        block = [[h[i][j] for j in w] for i in w]
        T = matmul(V, matmul(block, V))
        for k, i in enumerate(w):
            for l, j in enumerate(w):
                N[i][j] += c*T[k][l]
    return N


def actions():
    # The frames are transported by the group, so only the vertex indices move.
    for g in O:
        gi = next(h for h in O if act(g, h) == O[0])
        yield [3*O.index(act(gi, h))+a for h in O for a in range(3)]


def expand_tensor(roots):
    return [[A[i][j] for i in p for j in p] for p in actions() for A in roots]


def cubic(roots, flat, h, F):
    # Redistribute the cubic without changing it on the diagonal.
    third = dec("3").inv()
    mixes = matmul(F[:3], flat)
    changed, dual = [], []
    for C, mix in zip(roots, mixes):
        R = matmul(F, C)
        A = [[C[i][j]+third*(2*mix[m*i+j]-R[i][j]-R[j][i]) for j in idx] for i in idx]
        changed.append(A)
        dual.append(sum(matmul(h, matmul(A, h)), []))
    row = matmul(dual, transpose(expand_tensor(changed)))
    return [[a[j] for j in p] for p in actions() for a in row]


def local(F):
    B, M, roots, pairs = derivatives(F)
    positive(B, dec(".14"))
    h = positive(B, invert=True)
    N = quartic(M, pairs, h)
    flat = expand_tensor(roots)
    Y = positive(B, -dec("1.2"), invert=True)
    F0 = [[dec("1.89")*v for v in row] for row in Y]
    S0 = cubic(roots, flat, h, F0)
    L = [[F0[i][j]-dec(".035")*N[i][j]-dec(".026")*S0[i][j] for j in idx] for i in idx]
    T = cubic(roots, flat, h, L)
    D = dec(".995")-radius*dec("2.5")
    positive([[D*(i == j)-radius*(dec(".1")*T[i][j]+radius*N[i][j]) for j in idx] for i in idx])
    r2 = radius*radius
    t2 = gram_radius*gram_radius
    assert one > r2 and 8*one > 3*t2 and 16*r2-r2*r2 > 2*t2
    a = 2*(8*one).sqrt()+radius
    assert 34*one > a*a
    print("Local comparison verified. Position radius 0.145, Gram radius 0.409, growth 0.0007.")


def invariant():
    """Cover all tuples within position distance 0.04 of any octahedral orbit."""
    scale = 10**10
    r = dec(".135")+(48*one).sqrt()*dec(".0005")
    assert radius*radius > dec(".04")*dec(".04")+r*r

    def nearby(v):
        a, b, c = v
        return 24*((10000*b-5125*a)**2 + (10000*c-2905*a)**2) <= (1350*a)**2

    def excluded(rows):
        v = list(map(sum, zip(*rows)))
        G = [[0]*3 for _ in range(3)]
        # Scale the supported energy inequality by 40000*scale^3.
        const = -40*223348*scale**3
        for g in O[1:]:
            w = act(g, v)
            h = min(3*scale, isqrt(scale**2*dot(v, v)//(2*dot(v, v)-2*dot(v, w))))
            const += 240000*(3*h*scale**2-2*h**3)-32*h**3
            for i, k in enumerate(g):
                G[i][abs(k)-1] += (1 if k > 0 else -1)*(240000-16)*h**3
        for v in rows:
            for w in rows:
                val = const*dot(v, w)
                for i, j in product(range(3), repeat=2):
                    val += G[i][j]*(v[i]*w[j]+w[i]*v[j])
                if val <= 0:
                    return False
        return True

    def add(u, v):
        return tuple(a+b for a, b in zip(u, v))

    def visit(rows, depth):
        if all(map(nearby, rows)):
            return 1, 0
        if excluded(rows):
            return 0, 1
        assert depth < 9
        x, y, z = rows
        a, b, c = add(y, z), add(x, z), add(x, y)
        parts = ((add(x, x), b, c), (a, add(y, y), c), (a, b, add(z, z)), (a, b, c))
        return tuple(map(sum, zip(*(visit(t, depth+1) for t in parts))))

    near, far = visit(((1, 0, 0), (1, 1, 0), (1, 1, 1)), 0)
    print(f"Distance up to 0.04 from any octahedral orbit. {near} triangles local, {far} above 223.348.")


if __name__ == "__main__":
    frame = candidate()
    geometry(frame)
    local(frame)
    invariant()
