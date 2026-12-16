"""Role-dependent chord minorants and the optional monotone area transfer."""
from math import isqrt
from fractions import Fraction as R
import json
from pathlib import Path
import sys
import check16 as cc
from config import K,F,pairs,combinations,case
sys.path.insert(0,str(case.parent/'pair'))
from univariate import prove_nonneg,compose

def area_terms():
    data=json.loads((case.parent/'bulk'/'val.1.json').read_text())
    F=cc.ucheb_to_mono([cc.Q(v,10**12) for v in data['F']])
    p=compose([cc.as_fraction(x) for x in F],[R(-61,21),R(100,21)])
    assert prove_nonneg([-i*c for i,c in enumerate(p) if i],R('.4112'),R('.811'),True)[0]
    return [cc.Q(x.numerator,x.denominator) for x in p]

def role_bounds(lo,hi):
    def root(x):
        return isqrt(int((2-2*x)*4**60))
    a=cc.Q(root(hi),2**60)
    b=cc.Q(1+root(lo),2**60)
    assert cc.as_fraction(a*a)<=2-2*hi and cc.as_fraction(b*b)>=2-2*lo and a>0
    return a,b

def midpoint(K,row):
    r=(row['s0']+row['s1'])/2
    x=(2-row['lo']-row['hi']-r*r)/(row['hi']-row['lo'])
    val=cc.Q(0)
    for k in reversed(K):
        val=val*x+k
    residual=cc.Q(1)
    for M,e in row['minor'].values():
        for col in zip(*M):
            residual-=cc.Q((sum(col[::4])-sum(col[2::4]))**2,4**e)
    return residual/r-val

def verify(ct,file,hull=False,active=False,lowedge=None,prices=None,anglecap=False,force_allowed=False,shell=None,band=None,clip=None,allroles=False):
    data=json.loads(Path(file).read_text())
    if allroles:
        assert hull and not active and not lowedge and not prices and not data.get('prices')
        # These fields select the coordinates of the role polynomials only.
        # The quota bonuses below are disabled, so each local choice is possible.
        active=True
        lowedge='.60'
    assert data.get('active',False) is active
    assert data.get('low_edge')==lowedge
    assert data.get('shell')==shell
    assert data.get('band')==band
    assert data.get('clip')==clip
    assert not (active or lowedge) or ('roles' in data and hull)
    lam=R(data['lambda'])
    assert lam>=0
    poly=area_terms() if lam else []
    poly=[x*cc.Q(lam.numerator,lam.denominator) for x in poly]
    base=cc.minorant_loss
    credits={}
    intervals={'low':(None,R('.521')),'high':(R('.4112'),R('.811') if hull else R('.54'))}
    classes_of={e:1 for e in pairs if e[1] in F[e[0]]-K[e[0]]}
    extra='roles' in data
    charges={}
    loss0=cc.Q(0)
    assert not prices and not data.get('prices')
    ratios=[]
    if extra:
        from roles import check_classes,classes,domains,square_sides
        sides=square_sides()
        for row,v in data.get('ratios',[]):
            assert len(row)==3 and all(type(r) is int and r>0 for r in row)
            value=R(v)
            assert value>=0
            ratios.append(([cc.Q(r,1000) for r in row],cc.Q(value.numerator,value.denominator)))
        assert hull
        check_classes()
        parts=classes(bool(lowedge))
        classes_of={e:j for j,group in parts.items() for e in group}
        assert len(classes_of)==(144 if lowedge else 84)
    corner=None
    def loss(ct,i,j,orig):
        if corner is not None:
            corner.finish()
            if (i,j) in corner.sides:
                orig=cc.uadd(orig,corner.sides[i,j],-1)
        row=ct.pair[i,j]
        marked=cc.uadd(orig,cc.ucompose(poly,[row['mid'],row['rad']]),-1) if poly else orig
        if j in K[i]:
            if ratios and (i,j) in sides:
                rate=sum(v for _,v in ratios)
                marked=cc.uadd(marked,[rate*row['mid'],rate*row['rad']],-1)
            if not lowedge:return base(ct,i,j,marked)
        if (i,j) not in classes_of:return base(ct,i,j,orig)
        cls=classes_of[i,j]
        if extra:
            bounds=domains(cls,cc.as_fraction(row['lo']),cc.as_fraction(row['hi']),active,lowedge)
            forms=data['roles'][str(cls)]
        else:
            bounds=list(intervals.values())
            forms=[data['low'],data['high']]
        vals=[]
        for k,((a,b),blocks) in enumerate(zip(bounds,forms,strict=True)):
            low=cc.as_fraction(row['lo']) if a is None else a
            l,r=role_bounds(low,b)
            minor={name:cc.intmat(v,'role') for name,v in zip(('lo','hi'),blocks,strict=True)}
            rec=dict(row,s0=l,s1=r,minor=minor)
            P=marked if (cls==1 and k%2) or cls in (4,8,12) else orig
            if cls==1 and ratios:
                v=sum((w/r[k//2] if k%2 else w*r[k//2]) for r,w in ratios)
                P=cc.uadd(P,[v*(1+row['mid']),v*row['rad']])
            if cls==1 and corner is not None:
                P=cc.uadd(P,corner.diagonal[i,j][k],-1)
            c=midpoint(P,rec)
            ct.pair[i,j]=rec
            eps,_=base(ct,i,j,cc.uadd(P,[c]))
            ct.pair[i,j]=row
            vals.append(c-eps)
        credits[i,j]=vals
        return cc.Q(0),cc.Q(0)
    cc.minorant_loss=loss
    triple,area=cc.triple_poly,cc.Q(0)
    if 'cuts' in data:
        assert hull
        from triplecut import isforce
        assert anglecap or all(tag in ('solid','centroid','moment1','moment2','moment3') or isforce(tag) for tag,rate in data['cuts'])
        if any(isforce(tag) for tag,rate in data['cuts']):
            assert force_allowed
            print('Force inequalities assume stationary competitors in the d54 domain.')
        from triplecut import prepare
        triple,area=prepare(data,ct)
    if 'corners' in data:
        assert extra and anglecap
        from cornercheck import CornerTable
        corner=CornerTable(ct,data,triple,cc.triple_poly)
        cc.triple_poly=corner.triple
    try:
        dd=cc.verify(ct)
    finally:
        cc.minorant_loss=base
        cc.triple_poly=triple
    assert credits.keys()==classes_of.keys()
    bonus=cc.Q(0)
    if extra:
        for cls in (9,13,14):
            rows=[credits[e] for e in parts[cls]]
            assert len(rows)==24 and all(len(row)==2 for row in rows)
            bonus+=sum(v for u,v in rows)+sum(sorted(u-v for u,v in rows)[:12])
    if lowedge:
        from config import shell_edges
        eligible=shell_edges(shell)
        rows=[credits[e] for cls in (4,8,12) for e in parts[cls]]
        marked=[credits[e] for e,start in eligible.items() if start<R(lowedge)]
        assert len(rows)==60 and all(len(row)==2 for row in rows)
        bonus+=sum(min(u,v) for u,v in rows)
        if not allroles:
            assert marked
            bonus+=min(u-min(u,v) for u,v in marked)
    switches=[]
    for e in credits:
        if classes_of[e]!=1:continue
        opp=tuple(sorted(K[e[0]]&K[e[1]]))
        assert opp in credits and tuple(sorted(K[opp[0]]&K[opp[1]]))==e
        if e<opp:
            a,b=credits[e],credits[opp]
            assert len(a)==len(b)==(6 if extra else 2)
            allowed=[a[k]+b[k^1] for k in range(len(a))]
            bonus+=min(allowed)
            if active and not allroles:
                switches.append(min(allowed[:4])-min(allowed))
    if active and not allroles:
        assert len(switches)==6
        bonus+=min(switches)
    dd['bound']+=bonus-area-loss0
    dd['prices']=charges
    print('Diagonal credit',cc.dec_floor(bonus,18),'area multiplier',lam,flush=True)
    return dd
