"""Stationary three-point bound for two marked classes.
See accompanying proof. No floating calculation enters acceptance.
"""

from pathlib import Path
import math
import json
from fractions import Fraction

from check import X, Y, Z, one, Q, leg, cheb, gram, test_box
from initial import verify as positivity

TYPES = {"S": "AA", "D": "AA", "X": "AB", "Y": "BB"}
ROOTS = {"SSD": "AAA", "SXX": "ABA", "DXX": "ABA", "XXY": "ABB", "YYY": "BBB"}
RES = {"S": "SXX", "D": "DXX", "X": "XXY", "Y": "YYY"}
MARK = {"A": "SD", "B": "X"}


def eval_cheb(x, c):
    return sum(a * b for a, b in zip(c, cheb(x, len(c) - 1)))


def positive(p, u, v):
    a = p.to_dict()
    assert a and all(i[1] == i[2] == 0 for i in a)
    c = [Fraction(0)] * (max(i[0] for i in a) + 1)
    for i, val in a.items():
        c[i[0]] = Fraction(int(val.numerator), int(val.denominator))
    return positivity(c, u, v)


def sqrt_outer(a, up):
    den = 2**40
    r = math.isqrt(int(a.numerator) * den**2 // int(a.denominator))
    if up:
        r += 1
    return Fraction(r, den)


class Four:
    def __init__(self, path):
        data = json.loads(Path(path).read_text())
        d = 2 ** data["scale"]

        def frac(v):
            return Q(v, d)

        self.C = {t: frac(data["C"][t]) for t in COUNTS}
        self.mu = frac(data["mu"])
        assert self.mu >= 0
        self.Z = [gram(U, 2, d) for U in data["zonal"]]
        assert len(self.Z) <= 24
        self.F = {}
        for a, basis in MARK.items():
            R = data["roots"][a]
            K = len(R) - 1
            assert 2 <= K <= 12
            self.F[a] = [
                gram(A, K - k + 1 + (k <= MARKED_ORDER) * len(basis), d) for k, A in enumerate(R)
            ]
        self.h = {k: list(map(frac, v)) for k, v in data["h"].items()}
        self.st = {k: list(map(frac, v)) for k, v in data["st"].items()}
        assert all(len(v) <= 24 for v in [*self.st.values(), *self.h.values()])
        self.U = {}
        for p, (lo, hi) in BOX.items():
            dct = data["approx"][p]
            h = list(map(frac, dct["h"]))
            q = list(map(frac, dct["q"]))
            ep = frac(dct["ep"])
            er = frac(dct["er"])
            assert 0 <= ep and 0 <= er and len(h) <= 25 and len(q) <= 24
            self.U[p] = (h, q, ep, er)
            left = sqrt_outer(2 - 2 * hi, False)
            right = sqrt_outer(2 - 2 * lo, True)
            w = 1 - X**2 * Q(1, 2)
            z = (2 * w - hi - lo) * Q(1) / (hi - lo)
            R = 1 + (1 + w) * Q(1, 2) * sum(
                eval_cheb(z, self.st[p + a]) for a in TYPES[p]
            )
            H = eval_cheb(z, h)
            G = eval_cheb(z, q)
            n = positive(R - X * (H - ep), left, right)
            n += positive(1 - X**3 * (G - er), left, right)
            n += positive(X**3 * (G + er) - 1, left, right)
            print("  radial checks", p, n, flush=True)
        self.mc = {}
        for p, x in PAIRS.items():
            M = {}
            for t, y in COUNTS.items():
                if p in t:
                    assert y * t.count(p) % x == 0
                    M[t] = y * t.count(p) // x
            assert sum(M.values()) == 22
            self.mc[p] = M

    def kernel(self, a, u, v, w):
        t, p, z = u
        s, q, y = v
        A = w - t * s
        B = (1 - t * t) * (1 - s * s)
        R = [one, A]
        val = 0
        for k, F in enumerate(self.F[a]):
            if k >= 2:
                R.append(2 * A * R[-1] - B * R[-2])

            def feat(t, p, z):
                f = cheb(t, len(self.F[a]) - 1 - k)[: len(self.F[a]) - k]
                if k <= MARKED_ORDER:
                    f.extend(
                        (z if k == 0 else one) if p == i else one * 0 for i in MARK[a]
                    )
                assert len(f) == len(F)
                return f

            U = feat(t, p, z)
            V = feat(s, q, y)
            val += R[k] * sum(
                r * sum(x * b for x, b in zip(row, V)) for r, row in zip(U, F)
            )
        return val

    def share(self, t, u):
        w, p, z = u
        if t != RES[p]:
            return eval_cheb(z, [Q(0)] + self.h[p + t])
        h, q, ep, er = self.U[p]
        A = eval_cheb(z, h) - ep
        if p == "S":
            v = w - Q(13, 20)
            A -= self.mu * (v + Q(25, 16) * v * v)
        if p == "D":
            A += self.mu * Q(13, 20) * (w - Q(3, 10))
        for a in TYPES[p]:
            A -= self.kernel(a, u, u, one)
        i, j = map("AB".index, TYPES[p])
        A -= 2 * sum(zl[i][j] * b for zl, b in zip(self.Z, leg(w, len(self.Z))[1:]))
        A -= sum(
            n * eval_cheb(z, [Q(0)] + self.h[p + l])
            for l, n in self.mc[p].items()
            if l != t
        )
        return A * Q(1, self.mc[p][t])

    def polynomial(self, t):
        P = -self.C[t]
        U = []
        for x, p in zip([X, Y, Z], t):
            lo, hi = BOX[p]
            u = (lo + (hi - lo) * x, p, 2 * x - 1)
            U.append(u)
            P += self.share(t, u)
        for i, a in enumerate(ROOTS[t]):
            u, v, w = U[i], U[(i + 1) % 3], U[(i + 2) % 3][0]
            P -= 2 * self.kernel(a, u, v, w)
            for x, y in ((u, v), (v, u)):
                st = self.st[x[1] + a]
                h, q, ep, er = self.U[y[1]]
                P += (w - x[0] * y[0]) * eval_cheb(x[2], st) * eval_cheb(y[2], q)
                P -= sum(map(abs, st)) * er
        u, v, w = [u[0] for u in U]
        return P, 1 + 2 * u * v * w - u * u - v * v - w * w
