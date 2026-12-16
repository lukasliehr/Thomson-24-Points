"""Frame inequalities for mixed harmonic traces. Requires check_moment.py."""
from fractions import Fraction as Q
from types import SimpleNamespace
from functools import lru_cache
from moment3 import C
def leg(k):
    if k==0:return {0:Q(1)}
    p,r={0:Q(1)},{1:Q(1)}
    for j in range(1,k):
        h={i+1:v*Q(2*j+1,j+1) for i,v in r.items()}
        for i,v in p.items():h[i]=h.get(i,0)-v*Q(j,j+1)
        p,r=r,h
    return r
TAGS=('mix16','mix25','mix34','mix42','mix24','mix12','mix21','min15')
@lru_cache(None)
def source(tag):
    assert tag in TAGS
    i,j=int(tag[3]),int(tag[4])
    sig=1 if tag.startswith('mix') else -1
    assert 2*i+j<=10
    if i==4:
        assert sig==1 and leg(1)=={1:Q(1)}
        # G_1 o G_3 = (4 G_4 + 3 G_2)/7
        a=Q(7,4)*(Q(24,7)+C[3])
    else:a=Q(24,2*i+1)+sig*C[i]
    out={}
    p,q=leg(i),leg(j)
    def put(e,v):out[e]=out.get(e,Q(0))+sig*v
    for axis in range(3):
        for k,r in p.items():
            for n,b in p.items():
                put(tuple(k+n if l==axis else 0 for l in range(3)),-r*b/11)
                for m,d in q.items():
                    e=[0]*3
                    e[axis]=m;e[(axis+1)%3]=k;e[(axis+2)%3]=n
                    put(tuple(e),-2*r*b*d)
            for m,d in q.items():
                put(tuple(k+m if l==axis else 0 for l in range(3)),(a-2)*r*d/11)
    assert max(map(sum,out))<=10
    return SimpleNamespace(CONSTANT=24*sig*(a-1),rows=lambda t:out.copy())
