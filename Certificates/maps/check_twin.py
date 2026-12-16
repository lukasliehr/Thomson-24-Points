"""Adjacent degree-four exclusion. Only Q and Arb enter the proof."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import sys,math,json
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
    assert isinstance(N,int) and N>0 and len(d['Z'])==13
    Z=[]
    for rows in d['Z']:
        assert len(rows)==4 and all(len(r)==4 for r in rows)
        Z.append([[Q(sum(v*w for v,w in zip(r,s)),N*N) for r in rows] for s in rows])
    return Z,[Q(j,N) for j in d['coef']]
Z,coef=parse(base/'twin.json')
assert len(coef)==15
a=Q('.54'); b=Q('.811'); l=Q('.4112'); k=2*b-1
extra=[(0,2,k,2),(1,1,k,1),(2,2,k,1),(0,3,k,36),(1,3,b,36),(2,3,b,36),(3,3,b,153)]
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
    print('Univariate pieces',sum(single(i,j,z,u) for (i,j,u,n),z in zip(extra,coef[2:9])),flush=True)
    U=Q('223.347074052')
    T=sum(2*m[0][0]+2*m[1][1]+2*m[2][2]+18*m[3][3] for m in Z)
    L=2*coef[0]+4*coef[1]+sum(n*z for (i,j,u,n),z in zip(extra,coef[2:9]))-T
    assert L>U
    print('Minimum energy margin in millionths, floored',int((L-U)*10**6),flush=True)
def horner(p,t):
    v=arb(0)
    for c in reversed(p):v=c+t*v
    return v
def translate(p,c):
    q=[arb(0)]*len(p)
    for j in range(len(p)):
        for i in range(j+1):q[i]+=p[j]*math.comb(j,i)*c**(j-i)
    return q
def transfer():
    P=[Q(1)]
    R=[Q(0),Q(1)]
    Z=[Q(0)]
    for f in coef[10:]:
        Z=padd(Z,[f*v for v in R])
        P,R=R,padd([Q(0)]+[2*v for v in R],[-v for v in P])
    return compose(Z,[-Q('.6111')*5,5])
sh=transfer()
def adjusted(i,j,s,w):
    return list(map(ball,padd([w*v for v in poly(i,j)],[-s*v for v in sh])))
half=Q(1,2)
polys=[adjusted(i,j,s,w) for i,j,s,w in [(0,1,1,half),(0,0,0,half),(0,1,-1,half),(0,2,0,half),(1,2,0,1)]]
F=ball(coef[9]);CS=ball(Q('.84')**2)
@lru_cache(None)
def axis(i,L,H):
    c=ball((L+H)/2)
    d=arb(0,ball((H-L)/2))
    t=c+d
    w=arb(1) if i==4 else arb(1)/2
    p=translate(polys[i],c)
    dp=[j*p[j] for j in range(1,len(p))]
    f=w/(2-2*c).sqrt()-p[0]
    df=w/(2-2*t).sqrt()**3-horner(dp,d)
    return c,d,t,f,df
def ang(t,q,grad):
    u,v,w=t
    D=1+2*u*v*w-u*u-v*v-w*w
    if not D>0:return None
    h=D.sqrt()
    H=(1-CS)*D-2*CS*(1-u)*(1-v)*(1-w)
    r=(0,0,1) if q else (1,1,0)
    if not grad:
        val=-arb.pi()/2 if q else -arb.pi()
        for i,k in enumerate(r):
            if k:
                y,z=t[(i+1)%3],t[(i+2)%3]
                val+=((t[i]-y*z)/((1-y*y)*(1-z*z)).sqrt()).acos()
        return F*val,H
    ga=[];gh=[]
    for i,x in enumerate(t):
        j,k=(i+1)%3,(i+2)%3
        y,z=t[j],t[k]
        ga.append(F*(-r[i]+(r[j]*(z-x*y)+r[k]*(y-x*z))/(1-x*x))/h)
        gh.append(2*(1-CS)*(y*z-x)+2*CS*(1-y)*(1-z))
    return H,ga,gh
def check(dom,q,depth=0):
    idx=(2,3,4) if q else (0,0,1)
    axes=[axis(i,*t) for i,t in zip(idx,dom)]
    gr=ang([x[2] for x in axes],q,True)
    if gr is not None:
        H,ga,gh=gr
        if H<0:return 1
        val,hc=ang([x[0] for x in axes],q,False)
        val+=sum(x[3] for x in axes)-ball(coef[q])
        grad=[ga[i]+x[4] for i,x in enumerate(axes)]
        R=[x[1] for x in axes]
        def good(mu):
            return val-mu*hc+sum((g-mu*h)*d for g,h,d in zip(grad,gh,R))>0
        if good(arb(0)):return 1
        if hc+sum(h*d for h,d in zip(gh,R))<0:return 1
        for g,h in zip(grad,gh):
            if abs(h.mid())>0:
                mu=(g.mid()/h.mid()).mid()
                if mu>0 and good(mu):return 1
    if depth>50:raise ValueError((dom,q))
    i=max(range(3),key=lambda j:(dom[j][1]-dom[j][0]))
    L,H=dom[i];m=(L+H)/2
    return sum(check(dom[:i]+[t]+dom[i+1:],q,depth+1) for t in [(L,m),(m,H)])
if __name__=='__main__':
    scalar()
    # The first product may be long as well. A single short edge per triangle is allowed.
    for q in (0,1):
        for short in ((0,2) if q==0 else (0,1,2)):
            domain=[(a,b)]*3
            domain[short]=(l,b)
            print('type',q,'axis',short,'boxes',check(domain,q),flush=True)
    print('PASS. Delaunay triangulation has no adjacent degree-four vertices.')
