"""Rational radial checks, adapted from the 16-point reference proof."""
import math
from fractions import Fraction
from check import cheb
from initial import verify as positivity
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


