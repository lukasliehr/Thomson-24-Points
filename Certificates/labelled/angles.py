"""Support polynomials for the 32 triangular faces and 120 other two-spoke triangles."""
from config import K,F,pairs,Q,combinations,HULL_LEVEL
def weight(t,mode="angle",anglecap=False):
    es=list(combinations(t,2))
    hits=[k for k,(i,j) in enumerate(es) if j in K[i]]
    if len(hits)==3:
        # Gamma = (1-c^2)det - 2c^2(1-u)(1-v)(1-w).
        q=Q(84,100)**2
        ans={(0,0,0):1-3*q,(1,1,1):Q(2)}
        for j in range(3):
            e=tuple(int(i==j) for i in range(3))
            ans[e]=2*q
            ans[tuple(1-z for z in e)]=-2*q
            ans[tuple(2*z for z in e)]=q-1
        return ans
    if len(hits)!=2:return None
    h=3-sum(hits)
    i,j=es[h]
    if j in F[i] and not anglecap:return None
    common=len(K[i]&K[j])
    e=tuple(int(r==h) for r in range(3))
    uv=tuple(1-z for z in e)
    U=tuple(2*int(r==hits[0]) for r in range(3))
    V=tuple(2*int(r==hits[1]) for r in range(3))
    if j in F[i]:
        a=Q('.905')
        return {(0,0,0):a,e:1,uv:-1,U:-a/2,V:-a/2}
    if mode in ('d60','d57','d54'):
        a={'d60':Q(0),'d57':Q('.06'),'d54':Q('.15')}[mode]
        return {(0,0,0):a,e:-1,uv:1,U:-a/2,V:-a/2}
    if common==2 and mode not in ('min','hull'):
        # w-uv <= .15 sqrt((1-u^2)(1-v^2)).
        a=Q(15,100)
        return {(0,0,0):a,e:-1,uv:1,U:-a/2,V:-a/2}
    assert common in (1,2)
    # uv-w >= .34 sqrt((1-u^2)(1-v^2)).
    A=1-Q('.811')**2
    B=1-Q('.54')**2
    a=Q('.34')/(A+B)
    if mode in ('min','hull'):
        B=1-Q('.63')**2
        a=(Q('.52') if mode=='min' and common==1 else Q('.04'))/(A+B)
    return {(0,0,0):-a*(1+A*B),e:-1,uv:1,U:a,V:a,tuple(2*z for z in uv):-a}

def cuts(mode="angle",anglecap=False):
    result={}
    for t in combinations(range(24),3):
        w=weight(t,mode,anglecap)
        if w is not None:
            result[','.join(map(str,t))]=[{','.join(map(str,e)):str(c) for e,c in w.items()}]
    return result

def verify_geometry(mode="angle",anglecap=False):
    a,b=Q('.54'),Q('.811')
    alpha,beta=Q('.758'),Q('.351')
    for r,g in [(b,alpha),(a,beta)]:
        for u in (a,b):
            for v in (a,b):
                assert r-u*v<=0 or (r-u*v)**2<g*g*(1-u*u)*(1-v*v)
    assert 2*alpha**2-1<Q('.15')
    assert 4*alpha**3-3*alpha<-Q('.34')
    assert (alpha*beta+Q('.34'))**2<(1-alpha**2)*(1-beta**2)
    if mode in ('min','hull'):
        a=Q('.63')
        alpha=Q('.69')
        beta=Q('.238')
        for r,g in [(b,alpha),(Q('.54'),beta)]:
            for u in (a,b):
                for v in (a,b):
                    assert r-u*v<=0 or (r-u*v)**2<g*g*(1-u*u)*(1-v*v)
        assert 2*alpha**2-1<-Q('.04')
        assert 4*alpha**3-3*alpha<-Q('.52')
        assert (alpha*beta+Q('.52'))**2<(1-alpha**2)*(1-beta**2)
    if mode in ('d60','d57'):
        a=HULL_LEVEL[mode]
        alpha=Q('.706') if mode=='d60' else Q('.727')
        for u in (a,b):
            for v in (a,b):
                assert (b-u*v)**2<alpha*alpha*(1-u*u)*(1-v*v)
        assert 2*alpha**2-1<(Q(0) if mode=='d60' else Q('.06'))
    for i in range(24):
        path=[min(j for j in K[i] if len(K[i]&K[j])==1)]
        while len(path)<5:
            j=K[i]&K[path[-1]]-set(path)
            assert len(j)==1
            path+=list(j)
        for u,v in combinations(range(5),2):
            x,y=path[u],path[v]
            assert (y in K[x])==(v-u==1)
            assert (y in F[x] and y not in K[x])==(v-u==4)
            assert v-u not in (2,3) or len(K[x]&K[y])==4-(v-u)
    if anglecap:
        from math import factorial
        assert sum((-1)**i*Q('2.7')**(2*i)/factorial(2*i) for i in range(8))>-Q('.905')
    assert len(cuts(mode,anglecap))==(176 if anglecap else 152)

def enable(check16,mode="angle",anglecap=False):
    verify_geometry(mode,anglecap)
    check16.WEIGHTS=check16.WEIGHTS+('cut0',)
    base=check16.triple_poly
    def triple(ct,t):
        old=ct.sos.get(t,[])
        ct.sos[t]=[r for r in old if r[0]!='cut0']
        P=base(ct,t)
        ct.sos[t]=old
        for tag,d,u,e in old:
            if tag!='cut0':continue
            w=weight(t,mode,anglecap)
            assert w
            x=[check16.linear(ct.pair[edge],i) for i,edge in enumerate(combinations(t,2))]
            poly={}
            for power,a in w.items():
                term={(0,0,0):check16.Q(a.numerator,a.denominator)}
                for q,v in zip(power,x):
                    for _ in range(q):term=check16.pmul(term,v)
                check16.padd(poly,term)
            check16.padd(P,check16.pmul(poly,check16.sos_poly(d,u,e)),-1)
        return P
    check16.triple_poly=triple
if __name__=="__main__":
    verify_geometry()
