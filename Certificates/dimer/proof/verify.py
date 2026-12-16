"""Verify one crossing witness using exact arithmetic and the generalized N18 kernel."""
import json
import math
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python without -O")

import general as ck
from general import Q, test_box


def display(v):
    """For logging only."""
    return int(v.numerator) / int(v.denominator)


def check(path, executable):
    data = json.loads(Path(path).read_text())
    n, *args = data["geometry"]
    a, b, t, c, lam, side_lo, diag_hi = [Q(x, 10000) for x in args]
    assert n == 24 and 0 < a < b < 1
    target = Q(223347074052,10**9)
    p, h, m = (1 + a) / 2, t*t, n - 4
    print("Checking N", n, "target", target, "threshold", a, "upper", b, flush=True)
    second = Q(data.get("a2", args[0]), 10000)
    sigma = Q(data.get("sigma", 0), 2**data["scale"])
    assert a <= second <= b and sigma >= 0
    if second != a:
        print("Additional hypothesis of diagonal sum >=", a+second, flush=True)

    # Convex combination weights and the lower bound on 4 y.z
    assert p <= b and 0 < t < 1 and c > 0
    assert p*(p+(1-p)*t)**2 > b*b*(p+(1-p)*h)
    p0,p2=p,(1+second)/2
    assert 0 < lam <= (1-h)*p0/b
    if "mixed" in data:
        p=Q(data["mixed"], 10000)
        assert p0<=p<=b and p*p<=p0*p2
    else:
        assert second==a
    B=p0*(1-p2)
    D=(1-p0)*(1-p2)
    assert D-2*c*p<0
    assert B-2*c*p+(D-2*c*p)*h/2-c*c*2*h*(1+h/2)**2>0

    # Guaranteed side and diagonal intervals, then emptiness of contact triangles
    assert 2*c > b-p and (b-side_lo)/4 <= 2*c
    assert -1 <= side_lo <= b-8*c*(b-p)/(2*c-(b-p))
    assert 2*b*b/p0-1 <= diag_hi <= b
    assert (1+2*second)/3 > b*b and (1+a)/2 > b*b

    ck.BOX = {"S": (side_lo, b), "D": (a, diag_hi), "X": (Q(-1), b), "Y": (Q(-1), b)}
    ck.PAIRS = {"S": 4, "D": 2, "X": 4*m, "Y": math.comb(m, 2)}
    ck.COUNTS = {"SSD": 4, "SXX": 4*m, "DXX": 2*m,
                 "XXY": 4*math.comb(m, 2), "YYY": math.comb(m, 3)}
    ck.MARKED_ORDER = data["M"]
    assert 1 <= ck.MARKED_ORDER <= 12

    class Checker(ck.Four):
        def share(self, t, u):
            value = super().share(t, u)
            w, name, _ = u
            # The reference checker charged -mu*old in the residual share.
            # Replace just that term, including its multiplicity divisor.
            if t == ck.RES[name] and name in "SD":
                if name == "S":
                    v = w - Q(13, 20)
                    old = v + Q(25, 16)*v*v
                    new = w - p + (w-p)**2 * (Q(1)/(4*c))
                else:
                    old = -Q(13, 20)*(w-Q(3, 10))
                    new = -lam*(w-(a+second)/2)
                value += self.mu * (old-new) * Q(1, self.mc[name][t])
                if name == "D":
                    value -= sigma * (w-(a+second)/2) * Q(1, self.mc[name][t])
            return value

    if "segments" in data:
        from split import Split
        class Extended(Checker,Split):pass
        obj=Extended(path)
    else:obj=Checker(path)
    bound = sum(ck.COUNTS[t]*v for t, v in obj.C.items())
    bound -= sum(4*z[0][0] + m*z[1][1] for z in obj.Z)
    print("Raw", display(bound), flush=True)
    for t, count in ck.COUNTS.items():
        cost, nodes = obj.segment_cost(t,executable) if "segments" in data else test_box(t, *obj.polynomial(t), executable)
        bound -= count*cost
        print(t, "nodes", nodes, "loss", display(count*cost), flush=True)
    print("Bound", display(bound), "margin", display(bound-target), flush=True)
    assert bound > target
    print("PASS crossing excluded, margin in units of 1e-9 >=", int((bound-target)*10**9))


if __name__ == "__main__":
    check(sys.argv[1], Path(sys.argv[2]).resolve())
