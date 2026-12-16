"""Exact check of every graph sent to the individual pass. No numerical array package."""
import ctypes as ct
import sys,time,json
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'bulk'))
from tables import poly
import table
if not __debug__: raise RuntimeError("Enable assertions")
U=Q('223.347074052')
ranks=bytes((13,7,6,5,4,4))
vertices=range(24)
def slots(key):
    assert len(key)==47 and key[0]==87 and all(63<=z<=126 for z in key[1:])
    N=[set() for _ in vertices]
    for i,j in combinations(vertices,2):
        k=j*(j-1)//2+i
        if ((key[1+k//6]-63)>>(5-k%6))&1:N[i].add(j);N[j].add(i)
    assert sum(map(len,N))==132 and all(4<=len(n)<=7 for n in N)
    out=[]
    for i,j in combinations(vertices,2):
        m=len(N[i]&N[j])
        assert m<=3 and (j not in N[i] or m==2)
        out.append(4 if j in N[i] else m)
    return bytes(out)
def coefficients(weight,depth):
    z=json.loads(Path('../bulk/val.1.json').read_text())['F']
    assert len(z)==7 and all(type(t)==int for t in z) and weight>=0
    intervals=[(Q(-1),Q('.251')),(Q('-.662'),Q('.486')),(Q('-.501'),Q('.54')),(Q('-.501'),Q('.4866'))]
    non,n=table.table(6,depth,intervals)
    f=table.polynomials
    try:
        table.polynomials=lambda d:[poly(Q(weight,100),z)]+f(d)[1:]
        edge,m=table.table(6,depth,[(Q('.4112'),Q('.811'))])
    finally:table.polynomials=f
    assert n==m==14*(1<<depth) and len(non)==28*n and len(edge)==7*n
    return (ct.c_int64*(35*n))(*non,*edge),n
def stream(file):
    rows=Path(file).read_bytes().split(b'\n')
    assert rows[-1]==b'' and all(len(r)==47 for r in rows[:-1])
    return rows[:-1]
def verify(prefix):
    src=stream('../bulk/replay.g6')
    assert len(src)==63399 and sys.byteorder=='little'
    lib=ct.CDLL('./check_bound.so')
    check=lib.check_bound;check.restype=ct.c_int64
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    for p,(weight,d) in enumerate([(104,5),(110,5),(112,6),(96,6),(126,6)]):
        start=time.monotonic()
        left=stream(prefix+str(p)+'.g6')
        tab,n=coefficients(weight,d)
        keys=iter(left);target=next(keys,None)
        worst=Q(1000)
        with open(prefix+str(p)+'.bin','rb') as f:
            for i,key in enumerate(src):
                if key==target:
                    target=next(keys,None)
                    continue
                assert f.read(47)==key
                fac=f.read(2*24*sum(ranks))
                assert len(fac)==1872
                margin=Q(check(6,n,5,tab,slots(key),ranks,fac,None),1<<42)-U
                assert margin>0,(p,i,key,margin)
                worst=min(worst,margin)
            assert target is None and not f.read(1)
        print('PASS individual',p,'closed',len(src)-len(left),'remaining',len(left),'min margin in billionths',int(worst*10**9),'seconds',round(time.monotonic()-start,2),flush=True)
        src=left
    assert len(src)==156 and src==stream('pass4.g6')
    print('PASS. Ordered graph-specific comparisons.')
if __name__=='__main__':verify(sys.argv[1])
