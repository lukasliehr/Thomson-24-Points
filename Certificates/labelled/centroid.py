"""A consequence of the harmonic frame bound in ../finish/PROOF.md."""
from fractions import Fraction as Q
C=Q('8.47')
CONSTANT=24*(C-1)
def rows(t):
    g={}
    for i in range(3):
        e=tuple(int(j==i) for j in range(3))
        g[e]=(2*C-4)/22
        g[tuple(2*z for z in e)]=-Q(1,11)
        g[tuple(1-z for z in e)]=-2
    return g
if __name__=="__main__":
    assert Q(2,3)*Q(2,3)*2*Q('.114872')/Q('.46804')<(C-8)**2
