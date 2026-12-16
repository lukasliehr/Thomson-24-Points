"""Exact geometric inequalities for the independent triangulation census."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
if not __debug__: raise RuntimeError('Assertions required')
S=10**7
LO=4112*S//10000
HI=811*S//1000
M=17*S//100
def area_enclosed(a,b,c,d,e,f):
    # Ordered t_1 in [a,b], t_2 in [c,d], t_3 in [e,f].
    def det(x,y,z):
        return S**3+2*x*y*z-S*(x*x+y*y+z*z)
    # Lower interval and necessary projection Gram condition.
    D=min(det(x,y,z) for x,y,z in product((a,b),(c,d),(e,f)))
    D=max(D,882*(S-b)*(S-d)*(S-f)//184)
    if D>S**3+2*b*d*f-S*(a*a+c*c+e*e):return True
    # c^2/(1-c^2) = 441/184. Angle budget uses 2x that ratio.
    # B=2 atan(sqrt(Delta)/(1+sum t)).
    if D<=0: return False
    s=S+b+d+f
    X=isqrt(D*S)//s
    if X>S:return True
    lower=2*X-(2*X**3+3*S*S-1)//(3*S*S)
    if lower<=M:return False
    # asin(r)<=r+r^3/6+3r^5/(40(1-r^2)) for the maximum r=(1-t)/(1+t).
    P,R=S-a,S+a
    return (lower+M)*120*R**3*(R*R-P*P) > S*(120*P*R*R*(R*R-P*P)+20*P**3*(R*R-P*P)+9*P**5)
def prove_area(A):
    a,b,c,d,e,f=A
    c=max(a,c);e=max(e,c)
    d=min(d,f);b=min(b,d)
    if a>b or c>d or e>f:return 0
    if area_enclosed(a,b,c,d,e,f):return 1
    lengths=[b-a,d-c,f-e]
    i=2*lengths.index(max(lengths))
    if max(lengths)<2:raise ValueError(A)
    v=[a,b,c,d,e,f];u=v.copy()
    u[i]=v[i+1]=(u[i]+u[i+1])//2
    return prove_area(u)+prove_area(v)
def separating_triangle():
    t=Q(4112,10000);b=Q(811,1000);a=Q(54,100)
    assert 2*Q(84,100)**2-1==t
    def positive(A,B,C):
        return A>0 and 4*A*C>B*B
    assert positive(Q(3,2)*(1-t)-(a-b)**2,-(1-t)-2*b*(a-b),(1+t)/2-b*b)
    assert (1+t)/2-a*a > b*b*(1+(1+t)/2-2*a)
if __name__=='__main__':
    separating_triangle()
    n=prove_area([LO,HI]*3)
    print(f'PASS. No separating triangles. B > .17 and B > A(t) - .17 on {n} boxes.')
