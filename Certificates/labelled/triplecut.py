"""Adapter for a separately proved global inequality C + sum p_T >= 0."""
from functools import lru_cache
from importlib import import_module
from itertools import combinations
from fractions import Fraction
import check16 as cc

MIX=('mix16','mix25','mix34','mix42','mix24','mix12','mix21','min15')
SQUAREFORCE=()

def isforce(tag):
    return isinstance(tag,str) and tag in (set(SQUAREFORCE) | {'force'+str(i) for i in range(47)} | {'cond'+str(i) for i in range(10)} | {'centered'+str(i) for i in range(3)})

@lru_cache(None)
def source(tag):
    if tag in SQUAREFORCE:
        return import_module(tag)
    if tag.startswith('centered') and isforce(tag):
        import forcecenter
        return forcecenter.source(int(tag[8:]))
    if tag.startswith('cond') and isforce(tag):
        import forcecond
        return forcecond.source(int(tag[4:]))
    if isforce(tag):
        import forcepoly
        return forcepoly.source(int(tag[5:]))
    if tag.startswith('tri'):
        import triform
        return triform.source(tag)
    if tag in MIX:
        import mixed
        return mixed.source(tag)
    if tag in ('moment1','moment2','moment3'):
        try:
            mod=import_module(tag)
        except ModuleNotFoundError:
            mod=import_module('moment3')
        return mod.source(int(tag[-1])) if hasattr(mod,'source') else mod
    if tag not in ('solid','solid2','solid_uniform','centroid','channel7','quartic7'):
        raise ValueError('unknown triple source')
    return import_module(tag)

@lru_cache(maxsize=65536)
def rational(x):
    q=Fraction(x)
    return cc.Q(q.numerator,q.denominator)

def raw(module,t):
    return {e:rational(c) for e,c in (module.rows(t) or {}).items() if c}

@lru_cache(maxsize=1024)
def transform(items,box):
    linear=[]
    for i,(l,r) in enumerate(box):
        mid=(l+r)/2
        half=(r-l)/2
        linear.append(cc.padd(cc.axis_poly([mid],i),cc.axis_poly([cc.Q(0),half],i)))
    powers=[]
    for i in range(3):
        seq=[{(0,0,0):cc.Q(1)}]
        for j in range(max(e[i] for e,v in items)):
            seq.append(cc.pmul(seq[-1],linear[i]))
        powers.append(seq)
    out={}
    for e,v in items:
        part={(0,0,0):v}
        for i,k in enumerate(e):
            if k:part=cc.pmul(part,powers[i][k])
        cc.padd(out,part)
    return out

def prepare(data,ct):
    """Subtract lambda p_T before bounding each triple polynomial."""
    base=cc.triple_poly
    root=cc.Q(0)
    fixed={}
    varying=[]
    force=False
    for tag,mult in data.get('cuts',[]):
        module=source(tag)
        lam=rational(mult)
        assert lam>=0
        if isforce(tag) or tag.startswith('solid'):
            varying.append((module,lam))
            force |= isforce(tag)
        else:
            one=module.rows(ct.triples[0])
            assert all(module.rows(t)==one for t in ct.triples)
            cc.padd(fixed,raw(module,ct.triples[0]),lam)
        root+=lam*rational(module.CONSTANT)
        print('Additional global inequality',tag,'multiplier',mult,flush=True)
    if force:
        import forcepoly
        intervals={e:(cc.as_fraction(ct.pair[e]['lo']),cc.as_fraction(ct.pair[e]['hi'])) for e in ct.edges}
        forcepoly.domain(intervals)
        for tag,_ in data['cuts']:
            if tag in SQUAREFORCE:source(tag).domain(intervals)
    if not varying and not fixed:return base,root
    @lru_cache(None)
    def common(box):
        return transform(tuple(sorted(fixed.items())),box)
    def triple(ct,t):
        out=base(ct,t)
        box=tuple((ct.pair[e]['lo'],ct.pair[e]['hi']) for e in combinations(t,2))
        if fixed:cc.padd(out,common(box),-1)
        if varying:
            q={}
            for mod,lam in varying:
                if lam:
                    cc.padd(q,raw(mod,t),lam)
            if q:cc.padd(out,transform(tuple(sorted(q.items())),box),-1)
        return out
    cc.triple_poly=triple
    return base,root
