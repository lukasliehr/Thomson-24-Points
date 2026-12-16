"""Centered harmonic frame cubic. The real roots are labelled i,j,k and axes are ij,ik,jk."""
from fractions import Fraction as Q
from itertools import product
from types import SimpleNamespace
from functools import lru_cache

C={1:Q(452,1000),2:Q(692,1000),3:Q(1389,1000)}
LEG={1:{1:1},2:{0:Q(-1,2),2:Q(3,2)},3:{1:Q(-3,2),3:Q(5,2)}}

@lru_cache(None)
def source(index=3,sign=1):
    """C tr(A^2) - sign tr(A^3) >= 0. A is the centered harmonic frame operator."""
    assert index in C and sign in (-1,1)
    m=Q(24,2*index+1)
    c=C[index]
    constant=24*(c*(1-m)-sign*(1-3*m+2*m*m))
    out={}
    p=LEG[index]
    for i,j,k in product(p,repeat=3):
        e=(i,j,k)
        out[e]=out.get(e,Q(0))-6*sign*p[i]*p[j]*p[k]
    for ax in range(3):
        for i,j in product(p,repeat=2):
            e=tuple((i+j if t==ax else 0) for t in range(3))
            out[e]=out.get(e,Q(0))+(c+3*sign*(m-1))*p[i]*p[j]/11
    return SimpleNamespace(CONSTANT=constant,rows=lambda t:out.copy())
CONSTANT=source().CONSTANT
rows=source().rows
