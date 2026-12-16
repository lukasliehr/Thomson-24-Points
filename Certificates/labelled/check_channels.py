"""Exact algebra checks for the frame and trilinear inequalities. Standard Python."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import isqrt
import check_moment as mc
import framechannel as fc
import triform
import mixed
import channel7

if not __debug__:
    raise RuntimeError('Assertions required')
def add(p,e,c):
    p[e]=p.get(e,0)+c
    if not p[e]:del p[e]

def check_eigen(z,axes,k):
    """Check Laplace-Beltrami in the two coordinates incident at a vertex."""
    i,j=axes
    h=3-i-j
    out={}
    for e,v in z.items():
        a,b=e[i],e[j]
        add(out,e,(k*(k+1)-(a+b)*(a+b+1))*v)
        for t in (i,j):
            if e[t]>=2:
                p=list(e)
                p[t]-=2
                add(out,tuple(p),e[t]*(e[t]-1)*v)
        if a*b:
            p=list(e);p[i]-=1;p[j]-=1;p[h]+=1
            add(out,tuple(p),2*a*b*v)
    assert not out

def check_expansion(obj,pair,tri):
    """Check total = sum over all ordered pairs and all ordered triples."""
    assert obj.CONSTANT==24*(sum(pair.values())+sum(tri.values()))
    out={}
    for ids in permutations(range(3)):
        for e,v in tri.items():
            add(out,tuple(e[t] for t in ids),v)
    twice={}
    for a,v in pair.items():add(twice,a,2*v)
    for i,j,k in product(range(2),repeat=3):
        if i==j==k:continue
        for (u,v,w),coef in tri.items():
            add(twice,u*(i!=j)+v*(j!=k)+w*(i!=k),coef)
    for t in range(3):
        for deg,v in twice.items():
            key=tuple(deg if r==t else 0 for r in range(3))
            add(out,key,Q(v)/22)
    actual={e:v for e,v in obj.rows((0,1,2)).items() if v}
    assert max(map(sum,actual))<=10 and out==actual

def ordinary():
    for k in range(11):
        assert fc.P(k)=={n:c for n,c in enumerate(mc.P[k]) if c}
    for tag in mixed.TAGS:
        k,r=int(tag[3]),int(tag[4])
        s=1 if tag.startswith('mix') else -1
        beta=Q(7,4)*(Q(24,7)+mc.C[3]) if k==4 else s*Q(24,2*k+1)+mc.C[k]
        assert s>0 or k<4
        check_expansion(mixed.source(tag),
            {n:beta*x for n,x in fc.mul(fc.P(k),fc.P(r)).items()},
            {e:-s*x for e,x in fc.expand(k,r).items()})
    print('Mixed traces checked',len(mixed.TAGS))

def projected_frame(k,r,d,s,obj):
    indices,weights,Z=fc.channels(k,r)
    rebuild={}
    for i,j in product(indices,repeat=2):
        check_eigen(Z[i,j],(0,2),i)
        check_eigen(Z[i,j],(1,2),j)
        for key,x in Z[i,j].items():add(rebuild,key,x)
    assert rebuild==fc.expand(k,r)
    beta=Q(7,4)*(Q(24,7)+mc.C[3]) if k==4 else s*Q(24,2*k+1)+mc.C[k]
    check_expansion(obj,
        {n:beta*weights[d]*x for n,x in fc.P(d).items()},
        {e:-s*x for e,x in Z[d,d].items()})

def direct_coupling(tag):
    abc,f,p,s=triform.spec[tag]
    a,b,c=abc
    indices=range(a+b,abs(a-b)-1,-2)
    raw={(i,0,j):v*w for i,v in fc.P(a).items() for j,w in fc.P(b).items()}
    rebuilt={}
    for h in indices:
        z=fc.project(raw,0,indices,h)
        check_eigen(z,(0,2),h)
        for key,x in z.items():add(rebuilt,key,x)
    assert raw==rebuilt
    w,z=triform.projected(a,b,c)
    assert fc.project(raw,0,indices,c)=={e:w*v for e,v in z.items()}
    for axes,k in (((0,2),c),((0,1),a),((1,2),b)):
        check_eigen(z,axes,k)
    assert w>0 and w==fc.leg(fc.mul(fc.P(a),fc.P(b)))[c]
    value=triform.B(f)/w
    K=Q(1+isqrt(int(10**16*value)),10**8)
    assert p>0 and K*K*w>=triform.B(f)
    rem=list(abc);rem.remove(f);i,j=rem
    pair={}
    for n,v in fc.P(i).items():add(pair,n,v*K*p/2)
    for n,v in fc.P(j).items():add(pair,n,v*K/(2*p))
    check_expansion(triform.source(tag),pair,{e:-s*v for e,v in z.items()})

if __name__=='__main__':
    mc.verify()
    ordinary()
    projected_frame(1,6,7,1,channel7)
    print('Signed frame projection checked at (1,6,7).')
    for tag in triform.TAGS:direct_coupling(tag)
    print('PASS. Ordered sums and harmonic projections checked for',len(triform.TAGS),'trilinear inequalities.')
