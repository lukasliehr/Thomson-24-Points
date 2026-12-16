"""Directed proof of an area inequality on every 24-site Delaunay face.
The independent variables are the three pair products in increasing order."""
from flint import arb as R,ctx
from math import comb
from pathlib import Path
import json,sys
from fractions import Fraction as Q
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
ctx.prec=106
def ball(q):return R(q.numerator)/int(q.denominator)
a,b,c=Q('.4112'),Q('.811'),Q('.54')
scale=10**12
def read(path):
    v=json.loads(Path(path).read_text())
    def poly(name):
        h=v[name];assert len(h)==7 and all(type(z)==int for z in h)
        a=[Q(0)]*7;p=[Q(1)]+[Q(0)]*6;q=[Q(0),Q(1)]+[Q(0)]*5
        for d in h:
            a=[u+z*Q(d,scale) for u,z in zip(a,p)]
            p,q=q,[-p[0]]+[2*q[i-1]-p[i] for i in range(1,7)]
        return [ball(z) for z in a]
    return poly('F'),poly('H')
def horner(q,x):
    a=q[-1]
    for f in reversed(q[:-1]):a=a*x+f
    return a
def center(h,t,d):
    y=(100*t-61)/21
    z=[sum(h[j]*comb(j,i)*y**(j-i) for j in range(i,len(h))) for i in range(len(h))]
    return z[0],horner(z,100*d/21),horner([i*c for i,c in enumerate(z) if i],100*d/21)*100/21
def verify(path):
    F,H=read(path)
    @lru_cache(None)
    def row(p,q):
        t=ball((p+q)/2);r=ball((q-p)/2);d=R(0,r)
        return (t,t+d,r,*center(F,t,d),*center(H,t,d))
    def positive(p,q):
        if row(p,q)[7]>0:return 1
        assert q-p>Q(1,10**11)
        m=(p+q)/2
        return positive(p,m)+positive(m,q)
    def check(dom,dep=0):
        (l,h),(i,j),(k,m)=dom
        i=max(i,l);k=max(k,i);j=min(j,m);h=min(h,j)
        if l>h or i>j or k>m:return 1
        dom=[(l,h),(i,j),(k,m)]
        assert dep<60,dom
        W=list(zip(*[row(*e) for e in dom]))
        T,V,r,f0,f,fp,q0,q,qp=W
        u,v,w=V
        D=1+2*u*v*w-u*u-v*v-w*w
        if D*184<882*(1-u)*(1-v)*(1-w):return 1
        if D>0:
            s=sum(V);h=D.sqrt();E=[1+2*t-s for t in V]
            val=sum(x*y for x,y in zip(E,q))
            ders=[]
            for l in range(3):
                t=V[l];z=V[(l+1)%3]*V[(l+2)%3]-t
                ders.append(-E[l]/((1+t)*h)-fp[l]-(2*q[l]-sum(q)+qp[l]*E[l])/h+val*z/(D*h))
            u,v,w=T;g=(1+2*u*v*w-u*u-v*v-w*w).sqrt();s=sum(T)
            center0=2*(g/(1+s)).atan()-R.pi()/11-sum(f0)-sum(q0[i]*(1+2*t-s) for i,t in enumerate(T))/g
            if center0>sum(abs(d)*r[j] for j,d in enumerate(ders)):return 1
        t=max(range(3),key=lambda j:dom[j][1]-dom[j][0]);l,h=dom[t];m=(l+h)/2
        return sum(check(dom[:t]+[pair]+dom[t+1:],dep+1) for pair in [(l,m),(m,h)])
    print('positive',positive(a,b),flush=True)
    print('PASS. Area contribution checked',check([(a,b),(c,b),(c,b)]),'leaves',flush=True)
if __name__=='__main__':verify(sys.argv[1])
