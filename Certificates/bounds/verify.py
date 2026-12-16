"""Three-point checks with one threshold, specialized to N=24.

Uses the arithmetic of the 16- and 18-point reference proofs.
Only the supplied dyadic data are used. No optimizer is required.
"""
from pathlib import Path
import math,sys,json
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).parent/'ref'))
from check_cross import eval_cheb,positive,sqrt_outer
from check import X,Y,Z,one,Q,leg,cheb,gram,test_box
def display(x):return int(x.numerator)/int(x.denominator)
def rat(s):
    v=Fraction(s)
    return Q(v.numerator,v.denominator)
class Face:
    def __init__(self,path):
        data=json.loads(Path(path).read_text())
        self.n=24
        self.C=math.comb(self.n,3)
        assert data['n']==self.n and not data['factors']
        a,b=rat(data['theta']),rat(data['cap'])
        assert -1<a<b<1
        self.box=[(Q(-1),a),(a,b)]
        d = 2 ** data["scale"]
        self.F = [gram(R, len(R), d) for R in data["roots"]]
        self.neg = data["noncontact"]
        assert len(self.neg) == len(self.F)
        for k, (A, n) in enumerate(zip(self.F, self.neg)):
            assert 0 < n < len(A) and k + max(n, len(A) - n) - 1 <= 12
        self.Z = [Q(z * z, d * d) for z in data["zonal"]]
        self.c = Q(data["constant"], d)
        self.linear = [Q(z, d) for z in data["linear"]]
        assert len(self.linear) == 4 and len(self.Z) <= 24

        def frac(v):
            return Q(v, d)

        self.st = [list(map(frac, v)) for v in data["st"]]
        assert len(self.st) == 2 and max(map(len, self.st)) <= 24
        self.U = []
        for i, (lo, hi) in enumerate(self.box):
            rec = data["approx"][i]
            h = list(map(frac, rec["h"]))
            q = list(map(frac, rec["q"]))
            ep = frac(rec["ep"])
            er = frac(rec["er"])
            assert ep >= 0 and er >= 0 and len(h) <= 25 and len(q) <= 24
            self.U.append((h, q, ep, er))
            left = sqrt_outer(2 - 2 * hi, False)
            right = sqrt_outer(2 - 2 * lo, True)
            w = 1 - X**2 * Q(1, 2)
            z = (2 * w - hi - lo) * Q(1) / (hi - lo)
            R = 1 + (1 + w) * eval_cheb(z, self.st[i])
            H = eval_cheb(z, h)
            G = eval_cheb(z, q)
            n = positive(R - X * (H - ep), left, right)
            n += positive(1 - X**3 * (G - er), left, right)
            n += positive(X**3 * (G + er) - 1, left, right)
            print("radial checks", i, n, flush=True)

    def kernel(self, u, v, w):
        t, a, H = u
        s, b, K = v
        A = w - t * s
        B = (1 - t * t) * (1 - s * s)
        R = [one, A]
        val = 0
        for k, F in enumerate(self.F):
            if k >= 2:
                R.append(2 * A * R[-1] - B * R[-2])
            p = self.neg[k]
            U = range(p, len(F)) if a else range(p)
            V = range(p, len(F)) if b else range(p)
            val += R[k] * sum(
                H[i] * sum(F[r][q] * K[j] for j, q in enumerate(V))
                for i, r in enumerate(U)
            )
        return val

    def polynomial(self, j):
        a, b, c, d = self.linear
        P = (
            -self.c
            + a * Q(j, self.n-2)
            + b * int(j == 3)
            + c * (j * (j - 1) // 2)
            + d * Q(1, self.C)
        )
        slots = []
        coords = []
        for i, x in enumerate((X, Y, Z)):
            edge = int(i >= 3 - j)
            lo, hi = self.box[edge]
            t = lo + (hi - lo) * x
            y = 2 * x - 1
            coords.append(y)
            u = (t, edge, cheb(y, 12))
            slots.append(u)
            h, q, ep, er = self.U[edge]
            A = eval_cheb(y, h) - ep - 2 * self.kernel(u, u, one)
            A -= 2 * sum(z * p for z, p in zip(self.Z, leg(t, len(self.Z))[1:]))
            P += A * Q(1, self.n-2)
        for i in range(3):
            h = (i + 1) % 3
            w = slots[(i + 2) % 3][0]
            P -= 2 * self.kernel(slots[i], slots[h], w)
            for x, y in ((i, h), (h, i)):
                st = self.st[slots[x][1]]
                _, q, _, er = self.U[slots[y][1]]
                P += (
                    (w - slots[i][0] * slots[h][0])
                    * eval_cheb(coords[x], st)
                    * eval_cheb(coords[y], q)
                )
                P -= sum(map(abs, st)) * er
        u, v, w = [x[0] for x in slots]
        return P, 1 + 2 * u * v * w - u * u - v * v - w * w
