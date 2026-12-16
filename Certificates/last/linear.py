"""Rational assembly for the independent face-transfer check, no numerical dependencies."""
from fractions import Fraction as Q
import sys,math,json,subprocess
from itertools import combinations
from functools import lru_cache
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'pair'))
from univariate import legendre, prove_nonneg
if not __debug__:raise RuntimeError('Assertions required')
U=1<<40
goal=Q('223.347074052')
def graph(row):
    assert type(row)==str and len(row)==47 and row[0]=='W' and all(63<=ord(v)<=126 for v in row)
    n=24;N=[set() for _ in range(n)]
    for i,(l,k) in enumerate(combinations(range(n),2)):
        # combinations enumerates in the other order. Use the actual graph6 offset.
        p=k*(k-1)//2+l
        if ((ord(row[1+p//6])-63)>>(5-p%6))&1:N[l].add(k);N[k].add(l)
    pairs=list(combinations(range(n),2));edges=[z for z in pairs if z[1] in N[z[0]]]
    tri=[t for t in combinations(range(n),3) if all(y in N[x] for x,y in combinations(t,2))]
    assert len(edges)==66 and len(tri)==44 and all(len(N[i]&N[j])==2 for i,j in edges)
    return N,pairs,edges,tri
def cheb():
    p=[[Q(1)]+[Q(0)]*6,[Q(-61,21),Q(100,21)]+[Q(0)]*5]
    for j in range(2,7):
        a,b=p[-2:];p.append([Q(-122,21)*b[i]+(Q(200,21)*b[i-1] if i else 0)-a[i] for i in range(7)])
    return p
Ch=cheb()
L=[z+[Q(0)]*(7-len(z)) for z in legendre(6)[1:]]
def combine(w,p):
    return [sum(c*y[i] for c,y in zip(w,p)) for i in range(7)]
def floor(v):return (v.numerator*U)//v.denominator
def line(p):return [len(p)]+[floor(q) for q in p]
@lru_cache(None)
def hinge_base():
    H=json.loads((here.parent/'bulk/val.1.json').read_text())['H']
    assert len(H)==7 and all(type(z)==int for z in H)
    G=combine([Q(z,10**12) for z in H],Ch)
    assert prove_nonneg(G,Q('.4112'),Q('.811'),True)[0]
    return G

def check(data,exe,extra=None,sector=None,marked=None):
    # The proposed floors are only search hints. They must occupy one token each.
    for field,n in (('co',210),('cf',44)):
        values=data[field]
        assert type(values)==list and len(values)==n and all(type(x)==int for x in values)
    assert type(data['tol'])==int and 0<data['tol']<U//100
    key=data['key'];B=data['B'];lam=data['lam'];w=data['w']
    N,pairs,edges,tri=graph(key)
    for field in ('lo','hi'):
        assert type(data[field])==list and all(type(x) in (str,int,Q) for x in data[field])
    low={e:Q(t) for e,t in zip(edges,data['lo'],strict=True)}
    high={e:Q(t) for e,t in zip(edges,data['hi'],strict=True)}
    assert all(Q('.4112')<=low[e]<=high[e]<=Q('.811') for e in edges)
    opposite=set()
    for i,j in edges:
        if high[i,j]<=Q('.54'):
            u,v=sorted(N[i]&N[j])
            if all(low[tuple(sorted(e))]>=Q('.54') for e in [(i,u),(i,v),(j,u),(j,v)]):
                opposite.add((u,v))
    M=data['M']
    assert len(M)==66 and all(len(r)==3 and all(type(i)==int and i>=0 for i in r) for r in M)

    assert len(lam)==24 and w>=0 and all(type(i)==int and i>=0 for i in lam+[w])
    assert len(B)==39 and all(len(r)==24 and all(type(i)==int for i in r) for r in B)
    assert len(data['share'])==66 and all(len(z)<=6 and all(type(x)==int for x in z) for z in data['share'])
    ranges=[(-1,Q('.251')),(Q('-.662'),Q('.486')),(Q('-.501'),Q('.54')),(Q('-.501'),Q('.4866'))]
    coeffs={}
    for i,j in pairs:
        W=[Q(-2*sum(B[t][i]*B[t][j] for t in range(a,b)),U*U) for a,b in zip((0,13,20,26,31,35),(13,20,26,31,35,39))]
        coeffs[i,j]=combine(W,L)
    fix=Q(0)
    if marked is not None:
        j,s,beta,rho=marked
        assert type(j)==int and 0<=j<66 and type(beta)==type(rho)==Q and beta>=0 and rho>0
        x,y=edges[j]
        u,v=sorted(N[x]&N[y])
        assert (u,v) not in edges
        for a,b in [(x,u),(x,v),(y,u),(y,v)]:coeffs[tuple(sorted((a,b)))][1]+=beta
        coeffs[x,y][1]-=rho*beta
        coeffs[u,v][1]-=beta/rho
        other=(u,v)
        fix=beta*(rho+1/rho)
    G=hinge_base()
    # Multiply H by three nonnegative Bernstein parameters on the whole D-edge interval.
    def mul(p,q):
        r=[Q(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q):r[i+j]+=x*y
        return r
    a,b=Q('.4112'),Q('.811')
    y=[-a/(b-a),1/(b-a)];z=[b/(b-a),-1/(b-a)]
    mix=[mul(z,z),[2*x for x in mul(y,z)],mul(y,y)]
    def hinge(e):
        v=M[edges.index(e)]
        return mul(G,[sum(Q(r,U)*q[j] for r,q in zip(v,mix)) for j in range(3)])

    tr=sum(q*q for r in B for q in r)
    inp=[210,44,data['tol']];num=0
    for i,j in pairs:
        if j in N[i]:continue
        c=len(N[i]&N[j])
        assert c<len(ranges)
        a,b=ranges[c]
        if marked is not None and (i,j)==other:b=min(b,marked[1])
        if (i,j) in opposite:a=Q('-.243')
        inp.extend([floor(Q(a)),-floor(-b),data['co'][num],*line(coeffs[i,j])]);num+=1
    assert num==210
    sign={e:1 for e in edges}
    sector_weight=0
    if sector is not None:
        k,v=sector
        assert v in edges[k] and len(N[v])==6
        sector_weight=round(Q('.12')*U)
        seen=0
    for l,t in enumerate(tri):
        inp.append(data['cf'][l])
        for i in t:
            e=tuple(j for j in t if i!=j)
            R=data['share'][edges.index(e)]
            b=combine([Q(z*sign[e],U) for z in R],Ch[1:])
            a=[v/2+t for v,t in zip(coeffs[e],b)]
            m=lam[i]
            if sector is not None and i==v and not set(edges[k])<=set(t):
                m+=sector_weight
                seen+=1
            inp.extend([m,*line(a),*line(hinge(e)),floor(low[e]),-floor(-high[e])])
            sign[e]*=-1
    assert all(v==1 for v in sign.values())
    assert all(type(x)==int and -(1<<63)<=x<(1<<63) for x in inp)
    proc=subprocess.run([str(exe)],input=' '.join(map(str,inp)),text=True,check=True,capture_output=True)
    lower=list(map(int,proc.stdout.split()))
    assert len(lower)==254
    # pi < 3.141592653589794, also verified below.
    pi=Q('3.141592653589794')
    excess=Q(sum(lower),U)-2*pi*sum(lam)/U-Q(tr,U*U)-goal-fix
    if sector is not None:
        assert seen==4
        excess-=Q(sector_weight,U)*(2*pi-Q('2.68'))
    if extra is not None:extra.extend(lower)
    return excess,proc.stderr.strip().replace('\n',' ')
def atan_bound(n,k):
 return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k))
assert 16*atan_bound(5,15)-4*atan_bound(239,4)<Q('3.141592653589794')
if __name__=='__main__':
    for path in sys.argv[1:]:
        data=json.loads(Path(path).read_text());q,n=check(data,here/'boxtest')
        print(path,n,'margin',float(q),flush=True)
        assert q>0
