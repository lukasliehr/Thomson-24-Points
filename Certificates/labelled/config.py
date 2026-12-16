"""Snub graph intervals and octahedral labels for the N18-style solver."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import permutations, product, combinations
from math import prod
case=Path(__file__).parent

def rotations():
    for p in permutations(range(3)):
        sign=(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
        for a in product((1,-1),repeat=3):
            if prod(a)==sign:
                yield tuple(a[i]*(i+1) for i in p)
def act(g,x):
    return tuple((1 if j>0 else -1)*x[abs(j)-1] for j in g)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
rot=list(rotations())
group=[[rot.index(act(g,h)) for h in rot] for g in rot]
seed=(10**30,512488305191310234004645741210,290468124012041467714135265812)
X=[act(g,seed) for g in rot]
pairs=list(combinations(range(24),2))
cent={e:Q(round(Q(dot(X[e[0]],X[e[1]]),dot(seed,seed))*10**12),10**12) for e in pairs}
centers=[cent[e] for e in pairs]
def graph(t):
    return [{j for j in range(24) if i!=j and cent[tuple(sorted((i,j)))]>t} for i in range(24)]
K=graph(Q('.6'))
F=graph(Q('.4'))
assert len(set(centers))==16
assert all(len(p)==5 for p in K)
assert all(len(p)==6 for p in F)
HULL_LEVEL={'hull':Q('.63'),'d60':Q('.60'),'d57':Q('.57'),'d54':Q('.54')}
def widths(w,short=None):
    return int(w)
def shell_edges(shell=None):
    a,b,c=map(Q,shell.split(',')) if shell else (Q('.54'),)*3
    levels={cent[0,4]:a,cent[0,8]:b,cent[0,12]:c}
    assert all(Q('.54')<=t<v for v,t in levels.items())
    return {e:levels[cent[e]] for e in pairs if e[1] in K[e[0]]}
def diagonal_bounds(band):
    a,b=map(Q,band.split(','))
    assert Q('-.356')<=a<Q('.4112') and Q('.542')<b<=Q('.811')
    return a,b
def boxes(rad,initial=None,nocommon=Q('.31'),mode='snub',shell=None,band=None):
    """K is the retained map. F adds both diagonals in all six squares."""
    th=HULL_LEVEL.get(mode,Q('.63') if mode=='min' else Q('.54'))
    cap=Q('.811')
    if shell:
        assert mode=='d54'
        lower=shell_edges(shell)
    if band:
        assert mode=='d54'
        dl,dh=diagonal_bounds(band)
    rad=Q(rad,1000)
    B=[]
    for p,(i,j) in zip(centers,pairs):
        c=len(K[i]&K[j])
        if mode=='nocut':
            a,b=Q(-1),cap
        elif j in K[i]:
            a,b=(lower[i,j] if shell else th),cap
        else:
            a=Q(-1)
            b=Q('.622') if c==2 else th
            if c:
                a=max(a,2*c*th**2/(1+(c-1)*cap)-1)
                if shell:
                    total=sum(lower[tuple(sorted((h,r)))] for h in K[i]&K[j] for r in (i,j))
                    a=max(a,total**2/(2*c*(1+(c-1)*cap))-1)
            if j in F[i]:
                a=max(a,4*th**2/(1+(cap if mode in HULL_LEVEL else Q('.54')))-1)
            if not (F[i]&F[j]):
                b=nocommon
            if mode in ('retained','band','rim','cross','angle','split','edge','min') and c==0:
                b=min(b,Q('.351'))
            if mode in ('angle','split','edge','min','hull','d60','d57','d54'):
                b=(cap if mode in HULL_LEVEL and j in F[i] else min(b,Q('.540') if j in F[i] else Q('.516')))
            if band and j in F[i]:
                a=max(a,dl)
                b=min(b,dh)
            if mode=='cross':
                b=min(b,Q('.543') if j in F[i] else Q('.521'))
            if mode in ('split','edge','min','hull','d60','d57','d54') and j not in F[i]:
                count=len(F[i]&F[j])
                if count==0:b=min(b,Q('.251'))
                if count==1:b=min(b,Q('.486'))
            if mode=='graph':
                b=min(th,b)
            if mode=='tight':
                if c==0:b=Q('.10')
                elif c==1:b=Q('.40')
        limit=Q(2) if (mode=='band' and p<Q('.05')) or (mode in ('rim','edge') and p<Q('.60')) else rad
        B.append((max(a,p-limit),min(b,p+limit)))
    return B

def config(name,bounds,c=0,L=8,D=8,mask=False):
    C=Q(str(c))
    pb={}
    extra={}
    for u,(i,j) in enumerate(pairs):
        key=f'{i},{j}'
        lo,hi=bounds[u]
        assert -1<=lo<hi<1 and lo<=centers[u]<=hi
        pb[key]=[str(lo),str(hi)]
        if C and (not mask or centers[u]>Q('.05')):
            extra[key]=[float(t) for t in (-C*centers[u]**2,2*C*centers[u],-C)]
    return dict(name=name,N=24,D=D,class_sizes=[1]*24,pair_bounds=pb,pair_extra=extra,zonal=L,minor_deg=max(L,D),box_products=False,reference=223.3470740518051)
if __name__=='__main__':
    for j in range(1,24):
        print(j,float(cent[0,j]),len(K[0]&K[j]),len(F[0]&F[j]),tuple(map(float,boxes(2000)[j-1])))
