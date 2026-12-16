"""Cross-check all oriented block polynomials directly on a rational quadrilateral."""
from fractions import Fraction as Q
import starmodel as model
from itertools import product
from config import dot
def unit(u,v):
    a=1+u*u+v*v
    return tuple(Q(t,a) for t in (2*u,2*v,2-a))
def axis(V,W):
    return dot(V,W)
def norm(t,box):
    l,h=box
    return (2*t-l-h)/(h-l)
def test():
    J=model.boxes4()
    cc=model.cc
    A,B,C,D=P=[unit(*map(Q,v)) for v in [('.31','.03'),('.0','.26'),('-.29','-.01'),('.02','-.21')]]
    assert all(dot(p,p)==1 for p in P)
    def val(p,values):
        return sum(c*values[0]**i*values[1]**j*values[2]**k for (i,j,k),c in p.items())
    def evaluate(C):
        a,b,h=C
        return dot(a,b),dot(a,h),dot(b,h)
    def T(i,t):
        a,b=1,t
        for _ in range(i):a,b=b,2*t*b-a
        return a
    blocks=list(model.blocks())
    for tag,n,terms in blocks:
        kind=tag.startswith('root')
        r,k=map(int,tag[4 if kind else 7:].split('_'))
        m={};g={}
        def add(d,i,j,t):d[i,j]=d.get((i,j),0)+t
        for e,i,j,p in terms:
            for t in ([(A,C,B),(C,A,D)] if e==r else [(D,B,A),(B,D,C)]):
                x=list(map(norm,evaluate(t),J[e]))
                add(m,i,j,val(p,x))
        if kind:
            for h,q in ((A,[C,B,D]),(C,[A,D,B])):
                slots=[(j,d) for j in range(3) for d in range(6-k) if k or d or j==0]
                u=[dot(h,a) for a in q]
                v=list(map(norm,u,J[r]))
                for j,(b,d) in enumerate(slots):
                    for i,(a,c) in enumerate(slots[:j+1]):
                        y=dot(q[a],q[b])-u[a]*u[b]
                        z=(1-u[a]**2)*(1-u[b]**2)
                        left,right=1,y
                        for _ in range(k):left,right=right,2*y*right-z*left
                        add(g,i,j,left*T(c,v[a])*T(d,v[b]))
        else:
            p=[tuple(x+y for x,y in zip(a,b)) for a,b in [(A,C),(B,D)]]
            t=k/(1+J[r][0][1])
            for i,j in [(0,0),(0,1),(1,1)]:
                add(g,i,j,dot(p[i],p[j])-t*sum(dot(p[i],h)*dot(p[j],h) for h in (A,C)))
        assert m==g,(tag,next((x,m[x],g[x]) for x in m if m[x]!=g[x]))
    print('PASS. Verified all',len(blocks),'matrix expressions on the specified rational tuple.')
if __name__=='__main__':test()
