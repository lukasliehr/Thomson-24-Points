"""Exact frame norm bounds and cubic polynomial checks using standard Python."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'pair'))
from univariate import legendre, padd, pmul, compose, prove_nonneg
from moment3 import C,source

if not __debug__:raise RuntimeError('Assertions required')
U=Q('223.347074052')
# The minorant is the polynomial component of moments/center.json.
h=[Q(v,10**11) for v in [88757928629,67150306616,47615714023,31485026383,18764324057,9997635176,4195356991,1340664085,0,0,0,274386988,147707020,144428484]]
P=legendre(len(h)-1)
def combine(v):
    out=[Q(0)]
    for p,c in zip(P,v):
        out=padd(out,[c*x for x in p])
    return out
def square(i):
    p=pmul(P[i],P[i])
    v=[Q(0)]*len(p)
    for k in reversed(range(len(p))):
        v[k]=p[k]/P[k][k]
        p=padd(p,[-v[k]*x for x in P[k]])
    assert not any(p) and v[0]==Q(1,2*i+1) and min(v)>=0
    return v
def verify():
    assert min(h[1:])>=0
    p=combine(h)
    chord=[1]+[-x for x in compose(p,[1,0,Q(-1,2)])]
    ok,m,*_=prove_nonneg(chord,Q(0),Q(2),True)
    assert ok
    excess=2*U-552*h[0]+24*sum(h[1:])
    assert excess>0
    print('Minorant pieces',m,'ordered excess',excess)
    for i in [1,2,3]:
        v=square(i)
        d=2*i+1
        assert all(not x or h[k]>0 for k,x in enumerate(v) if k)
        B=excess*max(x/h[k] for k,x in enumerate(v) if k and x)
        assert C[i]>0 and C[i]**2>Q(d-1,d)*B
        print('degree',i,'tr(A^2) at most',B,'operator norm below',C[i])
        for sig in (-1,1):
            t=source(i,sig);terms=t.rows((0,1,2))
            m=Q(24,d)
            assert t.CONSTANT==24*C[i]*(1-m)-24*sig*(1-3*m+2*m*m)
            for e in product(range(2*i+1),repeat=3):
                y=-6*sig
                for a in e:y*=P[i][a] if a<=i else 0
                for axis in range(3):
                    if sum(e)==e[axis]:
                        y+=Q(2*C[i]+6*sig*(m-1),22)*pmul(P[i],P[i])[e[axis]]
                assert terms.get(e,0)==y
            assert all(len(e)==3 and min(e)>=0 and max(e)<=2*i for e in terms)
    print('PASS. Centered harmonic frame inequalities of degrees three, six and nine.')
if __name__=='__main__':verify()
