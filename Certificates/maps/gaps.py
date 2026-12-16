"""Improved product gaps in D. Requires all products >=.54 to be edges,
separation t<.811 and the stereographic support proof in ../geometry/README.md.
See PROOF.md for geometric reduction and details of the corner estimates.
"""
from math import isqrt
from itertools import product
D=10**7
B=811*D//1000
K=487*D//1000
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
def check_none():
    t=251*D//1000
    if not min(radius(t,B+K-D,y) for y in corners(D+t,B+K,B,K)):
        raise ValueError('zero azimuth')
    return check(t,B+K-D,D+t,B+K,-D,B,B,K,K)
if __name__=="__main__":
    from span import verify,remote
    verify()
    remote()
    a=check_none()
    print(f'PASS. With no common neighbors t < .251 in D ({a} boxes).')
