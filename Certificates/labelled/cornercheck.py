"""Exact conditioning of square-corner triple terms on a common diagonal role."""
from itertools import combinations
from math import comb
from types import SimpleNamespace
import check16 as cc
from config import group
from roles import classes,domains,square_sides
from triplecut import raw,source,rational,transform

TR=(0,1,4)
def compress_axis(poly,axis):
    n=max((e[axis] for e in poly),default=0)
    out=[cc.Q(0)]*(n+1)
    for i in range(1,n+1):
        ind=tuple(i if j==axis else 0 for j in range(3))
        out[i]=poly.pop(ind,cc.Q(0))
    return out

def substitute(poly,order,a,b):
    # Reorder the axes and substitute a+b*x in the diagonal coordinate.
    out={}
    for e,v in poly.items():
        i,j,k=(e[h] for h in order)
        for t in range(i+1):
            idx=t,j,k
            out[idx]=out.get(idx,cc.Q(0))+v*comb(i,t)*a**(i-t)*b**t
    return out

def record(l,h):
    return dict(lo=l,hi=h,mid=(l+h)/2,rad=(h-l)/2,shares={})
def parse(entry):
    out=[]
    for b in entry:
        d=b['deg']
        tag=b['w']
        assert type(d) is int and 0<=d<=20
        assert tag in ('one','det','lo0','hi0','lo1','hi1','lo2','hi2','cut0')
        A,e=cc.intmat(b['U'],'corner',rows=comb(d+3,3))
        out.append((tag,d,A,e))
    return out

class CornerTable:
    def __init__(self,ct,data,angle_base,full):
        self.ct=ct
        self.base=full
        self.positions={}
        self.diagonal={e:[[cc.Q(0)] for _ in range(6)] for e in classes()[1]}
        self.sides={e:[] for e in square_sides()}
        self.done=False
        for perm in group:
            t=tuple(sorted(perm[i] for i in TR))
            seq=[tuple(sorted((perm[i],perm[j]))) for i,j in combinations(TR,2)]
            assert t not in self.positions
            assert set(seq[1:])<=self.sides.keys() and seq[0] in self.diagonal
            self.positions[t]=seq
        assert len(self.positions)==24
        assert len(data['corners'])==6
        area=data.get('same_area',[])
        assert len(area) in (0,6)
        weights=list(map(rational,area))
        assert all(w>=0 for w in weights)
        d=ct.pair[0,1]
        q=ct.pair[0,4]
        assert all(ct.pair[e]['lo']==d['lo'] and ct.pair[e]['hi']==d['hi'] for e in self.diagonal)
        assert all(ct.pair[e]['lo']==q['lo'] and ct.pair[e]['hi']==q['hi'] for e in self.sides)
        D=domains(1,cc.as_fraction(d['lo']),cc.as_fraction(d['hi']),data['active'])
        stars=None
        if 'stars' in data:
            from starmodel import verify
            assert data['active']
            stars=verify(data['stars'],ct,data.get('shell'),data.get('band'),data.get('clip'))
        self.parts=[]
        for r,(lo,hi) in enumerate(D):
            d0=record(rational(lo),rational(hi))
            side=record(q['lo'],q['hi'])
            E=list(combinations(TR,2))
            fake=SimpleNamespace(kmax=-1,sos={TR:parse(data['corners'][r])},pair=dict(zip(E,(d0,side,side))))
            # With no shares or root terms this polynomial is minus the weighted squares.
            part=angle_base(fake,TR)
            if stars is not None:cc.padd(part,stars[r],-1)
            if weights:
                box=tuple((fake.pair[e]['lo'],fake.pair[e]['hi']) for e in E)
                for tag,lam in [('solid',weights[r]),('solid2',weights[r^1])]:
                    p=raw(source(tag),TR)
                    cc.padd(part,transform(tuple(sorted(p.items())),box),-lam)
            a=(d0['mid']-d['mid'])/d['rad']
            b=d0['rad']/d['rad']
            self.parts.append((part,a,b))
        self.todo=set(self.positions)

    def triple(self,ct,t):
        base=self.base(ct,t)
        if t not in self.positions:return base
        self.todo.remove(t)
        seq=self.positions[t]
        p,u,v=seq
        order=[list(combinations(t,2)).index(e) for e in seq]
        us=[];vs=[]
        for r,(part,a,b) in enumerate(self.parts):
            q=substitute(base,order,a,b)
            cc.padd(q,part)
            pure=compress_axis(q,0)
            us.append(compress_axis(q,1))
            vs.append(compress_axis(q,2))
            # The constant remains in q. Assign its lower bound to the diagonal pair.
            value,_=cc.lower_bound_box(q)
            pure[0]+=value
            orig=cc.ucompose(pure,[-a/b,1/b])
            self.diagonal[p][r]=cc.uadd(self.diagonal[p][r],orig)
        self.sides[u].append((p,us))
        self.sides[v].append((p,vs))
        return {}

    def finish(self):
        if self.done:return
        assert not self.todo
        for e,rows in self.sides.items():
            assert len(rows)==2
            (p,u),(q,v)=rows
            assert p!=q and not set(p)&set(q) and set(e)<=set(p+q)
            a=[cc.uadd(u[k],v[k^1]) for k in range(6)]
            # Every one of the six possible assignments dominates this same polynomial.
            lower=cc.Q(0)
            for k in range(1,6):
                b=cc.umono_to_cheb(cc.uadd(a[k],a[0],-1))
                lower=min(lower,b[0]-sum(abs(v) for v in b[1:]))
            self.sides[e]=cc.uadd(a[0],[lower])
        self.done=True
