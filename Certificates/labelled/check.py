"""Exact replay of a labelled N24 penalty witness. Run with assertions enabled."""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
from compact import unpack,check16
from config import pairs,centers,boxes,case,K,F,rot,X,dot,seed

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate replay")
check16.use_gmpy2()
if check16.Q is Q:
    try:
        from flint import fmpq
        check16.Q=fmpq
        check16.TAB.TM,check16.TAB.MC=check16.cheb_table(1),check16.mono_table(1)
        check16.BACKEND="flint.fmpq"
    except ImportError:
        pass
U=Q("223.347074052")

def verify_reference():
    # The local theorem places each ratio in the indicated unit interval at 10^-30.
    assert seed==(10**30,512488305191310234004645741210,290468124012041467714135265812)
    assert len(set(rot))==24
    for g in rot:
        assert sorted(map(abs,g))==[1,2,3]
        assert (-1)**sum(abs(g[i])>abs(g[j]) for i,j in combinations(range(3),2))*g[0]*g[1]*g[2]==6
    squares=[set(v) for v in combinations(range(24),4) if all(len(K[i]&set(v))==2 for i in v)]
    assert len(squares)==6 and set.union(*squares)==set(range(24))
    for (i,j),a in zip(pairs,centers,strict=True):
        assert abs(a-Q(dot(X[i],X[j]),dot(seed,seed)))+Q(6,10**30)<Q(1,10**12)
        assert j in K[i] if a>Q('.6') else j not in K[i]
        assert (j in F[i])==(j in K[i] or any({i,j}<=S for S in squares))
        assert abs(a-Q('.6'))>Q(1,10**6) and abs(a-Q('.05'))>Q(1,10**6)
    assert sum(a>Q('.05') for a in centers)==156

def verify(file,width,mode="snub",mask=False,force=None,lower_only=False,active=False,stationary=False,lowedge=None,prices=None,anglecap=False,shell=None,band=None,clip=None,allroles=False):
    assert type(width)==int and width>0
    assert mode in ('snub','nocut','graph','retained','band','rim','cross','angle','split','edge','min','hull','d60','d57','d54')
    assert not (active or lowedge or prices or anglecap) or mode=='d54'
    if allroles:
        assert mode=='d54' and not active and lowedge is None and not prices
        print('Checking all diagonal scenarios and all side roles without quotas.')
    verify_reference()
    if mode in ('angle','split','edge','min','hull','d60','d57','d54'):
        from angles import enable
        enable(check16,mode,anglecap)
    ct=unpack(file)
    assert ct.sizes==[1]*24 and sorted(ct.edges)==pairs and len(ct.triples)==2024
    error=Q(0)
    if shell:
        assert mode=='d54' and width==2000
        print('Side lower bounds in the three orbits j=4,8,12',shell)
    if band:
        assert mode=='d54' and width==2000
        print('Diagonal product bounds',band)
    if clip:
        assert mode=='d54' and width==2000
        from config import diagonal_bounds
        diagonal_bounds(clip)
        print('Additional bounds on all 12 diagonal products',clip)
    intervals=boxes(width,mode=mode,shell=shell,band=band)
    c=None
    for e,a,(lo,hi) in zip(pairs,centers,intervals,strict=True):
        row=ct.pair[e]
        assert check16.as_fraction(row['lo'])<=lo<=a<=hi<=check16.as_fraction(row['hi'])
        ex=list(map(check16.as_fraction,row['extra']))
        if mask and a<=Q('.05'):
            assert not any(ex)
            continue
        assert len(ex)==3 and ex[2]<0
        if c is None:
            c=-ex[2]
        t=ex[1]/(2*c)
        assert ex==[-c*t*t,2*c*t,-c]
        error+=(abs(t-a)+Q(1,10**12))**2
    assert error<Q(1,10**18)
    print("Domain",mode,"width in thousandths",width,"mask",mask,"coefficient",c,check16.BACKEND,flush=True)
    offset=Q(0)
    if force is not None:
        import json
        from radial import apply
        assert not mask
        dc,offset=apply(ct,json.loads(Path(force).read_text()))
        c-=dc
        assert c>0
        print("Stationary comparison, effective penalty",float(c),"error",float(offset),flush=True)
    if mode in ('split','edge','min','hull','d60','d57','d54'):
        from jointcheck import verify as split_verify
        assert (width==2000 or mode=='edge') and force is None
        dd=split_verify(ct,Path(file).with_suffix('.split.json'),mode in ('hull','d60','d57','d54'),active,lowedge,prices,anglecap,stationary and mode=='d54',shell,band,clip,allroles)
    else:
        dd=check16.verify(ct)
    B=check16.as_fraction(dd['bound'])-offset
    print("Lower bound",check16.dec_floor(B,18),"loss",check16.dec_ceil(U-B,18),flush=True)
    print("Triple residual loss",check16.dec_ceil(dd['triple_l1'],16),"pair loss",check16.dec_ceil(dd['minor_sum'],16),flush=True)
    if anglecap:print('The comparison assumes all four corner angles of every square are at most 2.68 radians.')
    for tag,value in dd.get('prices',{}).items():
        if value>0:
            limit=Q('1.04') if stationary else Q('.409')
            admissible=Q(prices[tag])+(B-U+c*(limit-Q(1,10**9))**2)/check16.as_fraction(value)
            print('Individual role sum tolerance',tag,check16.dec_floor(admissible,12))
    if active:print('The comparison assumes at least one of the twelve diagonals is at or above .54.')
    if lowedge:print('The comparison assumes at least one side in an orbit with lower endpoint below',lowedge,'is at or below that threshold.')
    if (active or lowedge) and B>U:
        print('PASS. These conditions contradict the energy ceiling.')
        return c,B,None
    assert B<=U
    q=(U-B)*10**12/c
    radius=Q(isqrt(q.numerator//q.denominator)+2,10**6)
    print("Error norm below",check16.dec_ceil(radius,6),flush=True)
    limit=Q('.211') if mask else Q('.409')
    if stationary:limit=Q('.619') if mask else Q('1.04')
    if lower_only:
        assert 0<radius and B>U-c*(radius-Q(1,10**9))**2
        print('PASS. Lower bound only. No local conclusion.')
        return c,B,radius
    assert 0<radius<=limit and B>U-c*(radius-Q(1,10**9))**2
    print("PASS. This domain and the energy ceiling imply the", "stationary theorem." if stationary else "local theorem.")
    return c,B,radius

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('file',type=Path)
    cli.add_argument('width',type=int,nargs='?',default=2000)
    cli.add_argument('--mode',choices=('snub','nocut','graph','retained','band','rim','cross','angle','split','edge','min','hull','d60','d57','d54'),default='snub')
    cli.add_argument('--mask',action='store_true')
    cli.add_argument('--force',type=Path)
    cli.add_argument('--lower-only',action='store_true')
    cli.add_argument('--active',action='store_true')
    cli.add_argument('--stationary',action='store_true')
    cli.add_argument('--low-edge',type=str)
    cli.add_argument('--anglecap',action='store_true')
    cli.add_argument('--shell',type=str)
    cli.add_argument('--band',type=str)
    cli.add_argument('--clip',type=str)
    cli.add_argument('--all-roles',action='store_true')
    cli.add_argument('--price',action='append',nargs=2,metavar=('TYPE','BOUND'))
    args=cli.parse_args()
    verify(args.file,args.width,mode=args.mode,mask=args.mask,force=args.force,lower_only=args.lower_only,active=args.active,stationary=args.stationary,lowedge=args.low_edge,prices=dict(args.price or []),anglecap=args.anglecap,shell=args.shell,band=args.band,clip=args.clip,allroles=args.all_roles)
