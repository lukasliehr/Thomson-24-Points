"""Small rational checks used in the map reduction."""
from fractions import Fraction as Q
from itertools import product
if not __debug__:
    raise RuntimeError('Assertions required')
a=Q('.54')
b=Q('.811')
c=Q('.84')
k=2*b-1
assert c*c>(1+b)/(5-3*b)
assert 2*c*c-1==Q('.4112')
assert (1+2*a)/3>b*b
assert 4*a*a/(1+a)-1>Q('-.243')
def tau(v):
    return k-2*(b-v)*(1-b)/(b-v+4*(1-b))
assert tau(k)==Q('.5464')
assert tau(a)<Q('.523')<a
assert k*b<a
A=max((b-x*y)**2/((1-x*x)*(1-y*y)) for x,y in product((a,b),repeat=2))
B=a/(1+a)
C=(k-a*a)/(1-a*a)
assert Q(1,2)<A<1 and 0<C<1 and 0<B<1
assert 2*A-1<B
assert 4*A*(1-A)*(1-C*C)>((2*A-1)*C-(2*B*B-1))**2
print('PASS. Covering excludes degree three. The two-witness, angular-span and diagonal inequalities hold.')
