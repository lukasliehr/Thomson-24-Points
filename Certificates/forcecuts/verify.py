"""Verification of the near-orbit radial loss. The actual optimizer is not used."""
from pathlib import Path
import sys
from fractions import Fraction
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'labelled'))
from forcepoly import functions,limits,cent,pairs,source,domain
from config import boxes,act,rot
from forcecond import endpoint,other
from forcecenter import sets,fit
sys.path.insert(0,str(root/'local'))
from check import candidate, dot, Ball, S

if not __debug__:raise RuntimeError('Assertions required')
def unit(x):
    return Ball(int(x*S),1)

def evalpoly(c,t):
    y=Ball(0)
    for z in reversed(c):
        y=y*t+unit(z)
    return y

def run():
    data=functions()
    base=candidate()[0][2]
    X=[act(g,base) for g in rot]
    total=0
    for e in pairs:
        i,j=e
        t=dot(X[i],X[j])
        lo,hi=limits[e]
        assert t>unit(lo) and unit(hi)>t
        p,q=data[e]
        assert len(p)==9 and len(q)==11
        v=evalpoly(q,t)
        assert v.m>v.r
        total+=2*(v.m+v.r)
    # Twice the directed radial error bounds each individual signed sum.
    assert 2*23*total*10**10<3*S
    for mode in ('d54','d57','d60','hull'):
        domain(dict(zip(pairs,boxes(2000,mode=mode),strict=True)))
    print('All labelled radial bounds verified. Aggregate cut slack below 3e-10 at the orbit.')
    for m in range(5):
        total=0
        for i,j in pairs:
            e=i,j
            t=dot(X[i],X[j])
            if cent[e]==cent[0,1]:
                a=(2-2*t).sqrt().inv()*(1+t)*unit(Fraction(1,2))
                v=[]
                for sign in (-1,1):
                    h,y=endpoint(m,sign)
                    err=evalpoly(y,t)-a*evalpoly(h,t)
                    v.append(err.m+err.r)
                total+=2*max(v)
            else:
                p,q=other(m,cent[e],*limits[e])
                w=evalpoly(q,t)
                total+=4*(w.m+w.r)
        assert total*10**10<S
        print('Diagonal mode',m,'verified. Both signed slacks below 1e-10 at the orbit.')
    for mode,labels in enumerate(sets):
        bound=0
        # All directed roots occur through the same isometric group action.
        for k in labels:
            e=0,k
            z=cent[e]
            l,h=limits[e]
            scale=max(abs(z-l),abs(z-h))
            d=Fraction(".08") if z>Fraction(".60") else Fraction(".25")
            t=dot(X[0],X[k])-unit(z)
            correction=unit(1/scale)*(unit(d/2)+unit(1/(2*d))*t*t)
            for j in range(1,24):
                e=0,j
                p,q=fit(cent[e],*limits[e])
                w=evalpoly(q,dot(X[0],X[j]))
                if j==1:
                    w=w*correction
                bound+=48*(w.m+w.r)
        assert bound*10**9<S
        print('Centered tag',mode,'verified. Slack below 1e-9 at the orbit.')
if __name__=="__main__":run()
