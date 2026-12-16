"""Role-dependent 4-site angular matrices and projected two-sum Gram matrices."""
import check16 as cc
from config import Q,boxes,pairs,group
from roles import domains

def test4():
    # Coordinates of the four oriented corners (diagonal first, root last).
    corners=set((p[0],p[1],p[4]) for p in group)
    assert len(corners)==24
    for a,c,b in corners:
        d,=[h for i,j,h in corners if i==c and j==a]
        assert len({a,b,c,d})==4
        assert (d,b,a) in corners and (b,d,c) in corners

def boxes4(shell=None,band=None):
    q=dict(zip(pairs,boxes(2000,mode='d54',shell=shell,band=band)))
    D=domains(1,*q[0,1],True)
    return [(v,q[0,4],q[0,4]) for v in D]

def blocks(shell=None,band=None,clip=None):
    test4()
    add,mul,scale=cc.padd,cc.pmul,cc.pscale
    def q(t):
        t=Q(t)
        return cc.Q(t.numerator,t.denominator)
    one={(0,0,0):q(1)}
    J=boxes4(shell,band)
    assert all(-h<=l<h and h>0 for (l,h),_,_ in J)
    X=[[cc.axis_poly([q((a+b)/2),q((b-a)/2)],i) for i,(a,b) in enumerate(spec)] for spec in J]
    # The role r has diagonal AC at B and D. The tied root is A, with spokes AC,AB,AD.
    # AB and AD occur together at A, where the orientation is (D,B,A).
    for r in range(6):
        x,u,v=X[r];y=X[r^1][0]
        axes={(0,1):(r,(0,1)),(0,2):(r,(0,2)),(1,2):(r^1,(2,1))}
        for j in range(3):axes[j,j]=r,(j,j)
        kernels={}
        for (i,j),(s,(a,b)) in axes.items():
            opp=one if i==j else X[s][3-a-b]
            kernels[i,j]=cc.circle_kernels(5,X[s][a],X[s][b],opp)
        for k in range(6):
            slots=[(j,d) for j in range(3) for d in range(6-k) if k or d or j==0]
            terms=[]
            for j,(b,d) in enumerate(slots):
                for i,(a,c) in enumerate(slots[:j+1]):
                    s,(ax,bx)=axes[a,b]
                    w=mul(cc.axis_poly(cc.TAB.T(c),ax),cc.axis_poly(cc.TAB.T(d),bx))
                    terms.append((s,i,j,mul(kernels[a,b][k],w)))
            yield 'root%d_%d'%(r,k),len(slots),terms
        # The two diagonal sums U=A+C, V=B+D. Project on A,C with weight t.
        # Also include the unprojected comparison once per pair of roles.
        for proj in ((0,1) if r%2==0 else (1,)):
            t=q(proj/(1+J[r][0][1]))
            h=add(dict(one),x)
            w=add(dict(u),v)
            g=add(dict(one),y)
            l=add(dict(h),mul(h,h),-t)
            m=add(scale(w,q('0.5')),mul(h,w),-t)
            n=add(dict(g),mul(w,w),-t)
            yield 'project%d_%d'%(r,proj),2,[(r,0,0,l),(r,0,1,m),(r^1,0,1,scale(w,q('0.5'))),(r^1,1,1,n)]
    if clip:
        import support4
        yield from support4.blocks(J,clip)

def verify(data,ct,shell=None,band=None,clip=None):
    out=[{} for _ in range(6)]
    J=boxes4(shell,band)
    for e,box in [((0,4),J[0][1]),((0,1),(J[0][0][0],J[1][0][1]))]:
        assert tuple(cc.as_fraction(ct.pair[e][key]) for key in ('lo','hi'))==box
    used=set()
    for tag,n,terms in blocks(shell,band,clip):
        used.add(tag)
        U,e=cc.intmat(data[tag],'conditioned square',rows=n)
        F=cc.gram(U)
        for r,i,j,p in terms:
            cc.padd(out[r],p,cc.Q((1 if i==j else 2)*F[i][j],4**e))
    assert set(data)==used
    return out
