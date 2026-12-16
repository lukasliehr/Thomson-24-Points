"""Three-class angular bound on the degree of every triangulated hull.
Univariate inequalities over Q. The sector uses outward Arb balls."""
from pathlib import Path
from fractions import Fraction as Q
import sys,math,json
from functools import lru_cache
from flint import arb,ctx
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'pair'))
from univariate import legendre, compose, padd, prove_nonneg
if not __debug__: raise RuntimeError('Assertions required')
ctx.prec=106
def ball(q):return arb(q.numerator)/int(q.denominator)
def parse(path):
    d=json.loads(path.read_text())
    N=d['den']
    assert N>0 and len(d['Z'])==13
    Z=[]
    for rows in d['Z']:
        assert len(rows)==3 and all(len(r)==3 for r in rows)
        Z.append([[Q(sum(v*w for v,w in zip(r,s)),N*N) for r in rows] for s in rows])
    return Z,[Q(j,N) for j in d['coef']]
Z,coef=parse(base/'degree.json')
B,A,F,M,C,D,E,V=coef
a=Q('.54'); b=Q('.811'); l=Q('.4112')
assert F>=0 and min(M+V*(t-Q('.48')) for t in (l,a))>=0
def poly(i,j):
    p=[Q(0)]
    for h,z in zip(legendre(13)[1:],Z):
        p=padd(p,[2*z[i][j]*v for v in h])
    return p
def single(i,j,z,u):
    p=padd(poly(i,j),[z])
    h=[1]+[-v for v in compose(p,[1,0,Q(-1,2)])]
    s=10**10
    low=Q(math.isqrt(int((2-2*u)*s*s)),s)
    ok,n,*_=prove_nonneg(h,low,Q(2),True)
    assert ok,(i,j)
    return n
def scalar():
    print('Univariate pieces',sum(single(i,j,z,u) for i,j,z,u in [(0,2,B,2*b-1),(1,1,C,b),(1,2,D,b),(2,2,E,b)]),flush=True)
    U=Q('223.347074052')
    marg=[]
    for d in range(8,24):
        r=23-d
        T=sum(m[0][0]+d*m[1][1]+r*m[2][2] for m in Z)
        L=d*A-Q(44,7)*F+r*B+d*(d-3)//2*C+d*r*D+r*(r-1)//2*E-T
        assert L>U
        marg.append(L-U)
    print('Minimum energy margin in millionths, floored',int(min(marg)*10**6),flush=True)
def horner(p,t):
    v=arb(0)
    for c in reversed(p):v=c+t*v
    return v
def translate(p,c):
    q=[arb(0)]*len(p)
    for j in range(len(p)):
        for i in range(j+1):q[i]+=p[j]*math.comb(j,i)*c**(j-i)
    return q
polys=[list(map(ball,poly(i,1))) for i in (0,1)]
ff,mm,vv,aa=map(ball,(F,M,V,A))
@lru_cache(None)
def axis(i,L,H):
    c=ball((L+H)/2)
    d=arb(0,ball((H-L)/2))
    t=c+d
    # Value at the center, derivative on the whole interval.
    p=translate(polys[i],c)
    dp=[j*p[j] for j in range(1,len(p))]
    f=1/(2-2*c).sqrt()-p[0]
    df=1/(2-2*t).sqrt()**3-horner(dp,d)
    return c,d,t,f,df
def ang(u,v,t,kind,grad):
    p=1-u*u;q=1-v*v;r=t-u*v
    det=p*q-r*r
    if not det>0:return None
    h=det.sqrt()
    m=mm+vv*(u-ball(Q('.48'))) if kind else arb(0)
    w=t-1-u+v
    if not grad:
        return ff*(r/(p*q).sqrt()).acos()+m*w/h
    # derivatives of F theta + m (t-1-u+v)/sqrt(det)
    j=m*w/det
    return ((ff*(v-u*t)/p+(vv*w if kind else 0)-m+j*(u-t*v))/h,
            (ff*(u-v*t)/q+m+j*(v-t*u))/h,(-ff+m+j*r)/h)
def check(dom,kind,depth=0):
    x,y,z=(axis(int(i==2),*t) for i,t in enumerate(dom))
    gr=ang(x[2],y[2],z[2],kind,True)
    if gr is not None:
        C0=ang(x[0],y[0],z[0],kind,False)+(x[3]+y[3])/2+z[3]-aa
        if C0+(gr[0]+x[4]/2)*x[1]+(gr[1]+y[4]/2)*y[1]+(gr[2]+z[4])*z[1]>0:return 1
    if depth>40:raise ValueError((dom,kind))
    i=max(range(3),key=lambda j:(dom[j][1]-dom[j][0])*(13 if j==2 else 10))
    L,H=dom[i];m=(L+H)/2
    return sum(check(dom[:i]+[t]+dom[i+1:],kind,depth+1) for t in [(L,m),(m,H)])
if __name__=='__main__':
    scalar()
    print('Long spokes',check([(a,b),(a,b),(l,b)],False),flush=True)
    print('Short spoke',check([(l,a),(a,b),(a,b)],True),flush=True)
    print('PASS. Delaunay maximum degree seven.')
