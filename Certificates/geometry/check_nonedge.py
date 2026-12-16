"""Integer interval proof of t < .31 for nonedges with no common Delaunay neighbor.
Assumes a hull around the origin and a strict upper bound .811 on distinct products.
The repaired graph may replace .54-deleted diagonals inside the proved quadrilateral faces.
Run directly with Python 3. See README.md for derivation.
"""
from math import isqrt
from itertools import product
D=10**7
B=811*D//1000
K=2*B-D
def up(a,b):
    return -((-a)//b)
def corners(L,H,E,F):
    # y_1<=E, y_2<=F, L<=y_1+y_2<=H.
    return list({(E,t-E) for t in (L,H)}|{(t-F,F) for t in (L,H)})
def radius(T,H,y):
    a,d=y
    x=D*D-up(D*(a+d)**2,2*(D+T))-up(D*(a-d)**2,2*(D-H))
    return isqrt(x) if x>0 else 0
def close(T,H,y,z):
    a,d=y
    e,f=z
    v=(a-d)*(e-f)
    lo=(D*(a+d)*(e+f))//(2*(D+H))+(D*v)//(2*(D-(T if v>=0 else H)))
    return lo+radius(T,H,y)*radius(T,H,z)>D*B
def test(T,H,U,V,F,G,A,L0,E):
    # T<=t<=H, U<=u+d<=V, F<=f<=G.
    Y=corners(U,V,A,L0)
    ming=min(radius(T,H,y) for y in Y)
    if not ming: return False
    # Lower bound L on e+f from the same-side slope condition.
    L=D+T-up((V-D-T)*D,ming)
    if L<0: return False
    for _ in range(7):
        a=max(0,L-up((D+H)*F,D))
        if 2*F>=L:
            maxg2=D*D-F*F-(a*a*D*D)//(D*D-T*T)
        else:
            maxg2=D*D-(D*L*L)//(2*(D+H))
        if maxg2<0: return True
        L=max(L,D+T-up((V-D-T)*(isqrt(maxg2)+1),ming))
    if L>E+G:return True
    # Relax f>=F after updating L. The enlarged triangle contains the full domain.
    Z=corners(L,E+G,E,G)
    return min(radius(T,H,z) for z in Z)>0 and all(close(T,H,y,z) for y,z in product(Y,Z))
def check(T,H,U,V,F,G,A,L0,E,depth=0):
    U=max(U,D+T)
    if U>V or test(T,H,U,V,F,G,A,L0,E): return 1
    if depth>50:raise ValueError((T,H,U,V,F,G))
    spans=(3*(H-T),2*(V-U),G-F)
    j=spans.index(max(spans))
    vec=[T,H,U,V,F,G]
    left,right=vec.copy(),vec.copy()
    left[2*j+1]=right[2*j]=(vec[2*j]+vec[2*j+1])//2
    return check(*left,A,L0,E,depth+1)+check(*right,A,L0,E,depth+1)
def coverage(t,repaired):
    M=54*D//100
    n=0
    limits=[(B,K)]
    if repaired:
        if t < M+B-D: raise ValueError('duplicate witnesses possible')
        limits.append((M,B))
    for A,L0 in limits:
        if t>A+L0-D: continue
        if not min(radius(t,A+L0-D,y) for y in corners(D+t,A+L0,A,L0)):
            raise ValueError('zero azimuth')
        for F,E in limits:
            n+=check(t,A+L0-D,D+t,A+L0,-D,F,A,L0,E)
    return n
if __name__=='__main__':
    a=coverage(31*D//100,False)
    b=coverage(351*D//1000,True)
    print(f'PASS. With no common neighbors t < .31 in D ({a} boxes), t < .351 after repair ({b} boxes).')
