"""Supplementary interpreted replay of the three marked crossing comparisons.

Reuse the CAP radial, harmonic and triple kernels. Assemble mixed geometry
shares directly. Use independent matrix Bernstein conversion and subdivision.
The C++ checker, its depth rule and its per-box loss search are not used.
"""

import json
import math
import os
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "RAYON_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np

cap = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[3] / "Certificates"
src = (cap / "dimer" / "proof").resolve()
sys.path.insert(0, str(src))

import general as ck
from general import Q, eval_cheb, leg
from check import one

DEG = 24
N = DEG + 1
SCALE = 1 << 34
WEIGHT = 1 << DEG
LAMBDA_DEN = 1 << 20

# Power to Bernstein conversion with exact Python integers.
unit = math.lcm(*(math.comb(DEG, j) for j in range(N)))
CONVERSION = np.array([
    [unit * math.comb(i, j) // math.comb(DEG, j) for j in range(N)]
    for i in range(N)
], dtype=object)

# Direct dyadic subdivision, including both closed children at once.
left = np.array([
    [math.comb(i, j) << (DEG-i) for j in range(N)]
    for i in range(N)
], dtype=np.int64)
SPLIT = np.vstack((left, left[::-1, ::-1]))
assert np.all(SPLIT.sum(axis=1) == WEIGHT) and SPLIT.min() >= 0


def tensor(poly, upper=False):
    """Exact change of basis on three axes, then one directed rounding."""
    coeff = poly.to_dict()
    den = math.lcm(*(int(x.denominator) for x in coeff.values()))
    current = np.zeros((N, N, N), dtype=object)
    for ind, v in coeff.items():
        key = tuple(map(int, ind))
        assert min(key) >= 0 and max(key) <= DEG
        current[key] = int(v.numerator) * (den // int(v.denominator))
    for k in range(3):
        current = np.moveaxis(current, k, 0)
        current = (CONVERSION @ current.reshape(N, -1)).reshape(N, N, N)
        current = np.moveaxis(current, 0, k)
    divisor = unit**3 * den
    if upper:
        v = -((-current * SCALE) // divisor)
    else:
        v = (current * SCALE) // divisor
    assert min(v.ravel()) > -(1 << 38) and max(v.ravel()) < (1 << 38)
    return v.astype(np.int64)


def verify(poly, det):
    """Prove poly >= 0 wherever det >= 0 on the unit cube."""
    root = np.stack([tensor(poly), tensor(det, upper=True)], axis=-1)
    count = deepest = 0
    stack = [(root, 0)]
    while stack:
        box, depth = stack.pop()
        count += 1
        deepest = max(deepest, depth)
        p, d = box[..., 0], box[..., 1]
        if p.min() >= 0:
            continue
        neg = p < 0
        dn = d[neg]
        if dn.max() < 0:
            # Try a dyadic multiplier, rounding the necessary ratio upwards.
            # The final comparison checks every coefficient simultaneously.
            numerator = -int(((-p[neg] * LAMBDA_DEN) // dn).min())
            if 0 < numerator <= 4 * LAMBDA_DEN:
                if np.all(p * LAMBDA_DEN >= d * numerator):
                    continue

        assert depth < 60, (depth, count)
        # Each row has nonnegative entries summing to 2^24. Since all input
        # magnitudes are below 2^38, partial sums and rounding fit in int64.
        # Rounding a convex combination preserves the same integer range.
        children = (SPLIT @ box.reshape(N, -1)).reshape(2, N, N, N, 2)
        children[..., 1] += WEIGHT - 1
        children >>= DEG
        # Cyclic coordinate order makes the next split perpendicular.
        stack.extend((np.moveaxis(child, 0, 2).copy(), depth+1) for child in children)
    return count, deepest


def geometry(data, first, second):
    """Check the scalar hypotheses of the crossing inequality over Q."""
    n, *args = data["geometry"]
    a, b, t, c, slope, side, hi = [Q(x, 10000) for x in args]
    a2 = Q(data.get("a2", args[0]), 10000)
    assert n == 24 and a == Q(first, 1000) and a2 == Q(second, 1000)
    assert b == Q(811, 1000) and 0 < a <= a2 <= b < 1
    assert "segments" not in data and data["M"] == 5
    p0, p2 = (1+a)/2, (1+a2)/2
    p = Q(data["mixed"], 10000) if "mixed" in data else p0
    assert p0 <= p <= b and p*p <= p0*p2
    h = t*t
    assert 0 < t < 1
    assert p0 * (p0 + (1-p0)*t)**2 > b*b * (p0 + (1-p0)*h)
    assert 0 < slope <= (1-h)*p0/b
    linear = p0*(1-p2) - 2*c*p
    mixed = (1-p0)*(1-p2) - 2*c*p
    assert mixed < 0 < linear + mixed*h/2 - c*c*2*h*(1+h/2)**2
    assert -1 <= side < b and 2*b*b/p0 - 1 <= hi <= b
    z = (b-side)/4
    assert 0 < z <= 2*c and 2*c*z/(2*c+z) >= b-p
    return a, a2, b, c, slope, side, hi, p


def audit(filename, first, second, loss):
    path = src / filename
    data = json.loads(path.read_text())
    a, a2, b, c, slope, side, hi, p = geometry(data, first, second)
    sigma = Q(data.get("sigma", 0), 2**data["scale"])
    ck.BOX = {"S": (side, b), "D": (a, hi), "X": (Q(-1), b), "Y": (Q(-1), b)}
    ck.PAIRS = {"S": 4, "D": 2, "X": 80, "Y": 190}
    ck.COUNTS = {"SSD": 4, "SXX": 80, "DXX": 40, "XXY": 760, "YYY": 1140}
    ck.MARKED_ORDER = data["M"]
    assert sum(ck.COUNTS.values()) == math.comb(24, 3)

    class Direct(ck.Four):
        """Use the final side and diagonal charges with their signs directly."""

        def share(self, kind, u):
            w, name, z = u
            if ck.RES[name] != kind:
                return eval_cheb(z, [Q(0)] + self.h[name+kind])
            h, _, ep, _ = self.U[name]
            r = eval_cheb(z, h) - ep
            if name == "S":
                r -= self.mu * (w-p + (w-p)**2 * (Q(1)/(4*c)))
            if name == "D":
                r += (self.mu*slope - sigma) * (w - (a+a2)/2)
            for anchor in ck.TYPES[name]:
                r -= self.kernel(anchor, u, u, one)
            i, j = map("AB".index, ck.TYPES[name])
            for ell, matrix in enumerate(self.Z, 1):
                r -= 2 * matrix[i][j] * leg(w, ell)[ell]
            for other, num in self.mc[name].items():
                if other != kind:
                    r -= num * eval_cheb(z, [Q(0)] + self.h[name+other])
            return r * Q(1, self.mc[name][kind])

    print("Checking", filename, flush=True)
    obj = Direct(path)
    assert obj.mu >= 0 and sigma >= 0
    # Charge the same fixed loss to all 2,024 triples up front.
    bound = sum(ck.COUNTS[t] * (v-loss) for t, v in obj.C.items())
    bound -= sum(4*z[0][0] + 20*z[1][1] for z in obj.Z)
    ceiling = Q(223347074052, 10**9)
    assert bound > ceiling
    print("Uniform loss per triple", loss, flush=True)
    for kind in ck.COUNTS:
        poly, delta = obj.polynomial(kind)
        nodes, depth = verify(poly+loss, delta)
        print(kind, "boxes", nodes, "maximum depth", depth, flush=True)
    print("PASS. Lower bound", int(bound * 10**10), "/ 10^10 rounded down.", flush=True)


if __name__ == "__main__":
    audit("mixed9_.516_.54.json", 516, 540, Q(1, 10**6))
    audit("5210-8110-9f.json", 521, 521, Q(1, 10**6))
    audit("mixed9_.509_.542.json", 509, 542, Q(6, 10**6))
