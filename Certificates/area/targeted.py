"""Regenerate integer witness proposals. Acceptance is decided separately by certify.py."""
from fractions import Fraction as Q
import ctypes as ct
from functools import lru_cache
import sys, time, json
from pathlib import Path
import multiprocessing as mp
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"bulk"))
import table
U=Q("223.347074052")
RANK=bytes([13,7,6,5,4,4])
EDGE=8

def adj(key):
    vals=np.frombuffer(key[1:],dtype='u1')-63
    bits=np.unpackbits(vals[:,None],axis=1)[:,2:].reshape(-1)
    a=np.zeros((24,24),dtype=np.int32);a[np.tril_indices(24,-1)]=bits
    return a+a.T

def kernel(kind='stable'):
    lib=ct.CDLL('./'+kind+'.so')
    fast=lib.minimize
    fast.restype=ct.c_double;fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    lib.set.argtypes=[ct.c_void_p]
    return lib
I,J=np.triu_indices(24,1)

def tags(A):
 assert A.shape==(24,24) and A.sum()==132 and ((A==0)|(A==1)).all() and (A==A.T).all() and max(A.sum(axis=1))<=7
 assert not A.diagonal().any()
 C=(A@A)[I,J]
 assert max(C)<=7 and (C[A[I,J]==1]==2).all()
 return np.where(A[I,J],EDGE,C).astype(np.uint8)
def polynomials(weight,z):
 # x=(100t-61)/21 = (39-50r^2)/21
 C=[Q(0)]*14; C[0]=Q(1);x=[Q(1)];y=[Q(39,21),Q(-50,21)]
 for c in z:
    for i,v in enumerate(x):C[1+2*i]+=v*Q(2*weight*c,100*10**12)
    w=[Q(0)]*(len(y)+1)
    for i,v in enumerate(y):
        w[i]+=v*Q(78,21)
        w[i+1]-=v*Q(100,21)
    for i,v in enumerate(x):w[i]-=v
    x,y=y,w
 return C

def strips():
    # c=0,1,2,3 then edge
    return [(Q(-1),Q('.251')),(Q('-.662'),Q('.486')),(Q('-.501'),Q('.54')),(Q('-.501'),Q('.4866')),(Q('.4112'),Q('.811'))]
def sel(A):
    k=tags(A);assert not ((k<8)&(k>3)).any()
    return np.minimum(k,4).astype('u1')
@lru_cache(None)
def prep(file,wt,depth):
    z=json.loads(Path(file).read_text())['F']
    h=table.polynomials(6)
    coef,n=table.table(6,depth,strips())
    try:
        f=table.polynomials
        p=polynomials(wt,z)
        table.polynomials=lambda d:[p]+h[1:]
        y,j=table.table(6,depth,strips()[-1:])
        assert j==n
        coef[-len(y):]=y[:]
    finally:table.polynomials=f
    return coef,n
@lru_cache(None)
def access(kind):
    lib=kernel(kind)
    chk=lib.check_bound;chk.restype=ct.c_int64
    chk.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    return lib
def check(st,buf,tabs):
    assert len(buf)==2*24*sum(RANK) and len(st)==276 and max(st)<=4
    tab,k=tabs
    return Q(access('fast').check_bound(6,k,5,tab,st,RANK,buf,None),1<<42)-U
def process(args):
    kind,steps,file,wt,seed,depth,rows=args
    start=time.monotonic();ts=prep(file,wt,depth)
    lib=access(kind);V=np.zeros((sum(RANK),24))
    F=np.array(json.loads(Path(file).read_text())['F'])/10**12
    coeff=np.tile(F*2*wt/100,(8,1))
    lib.set(coeff.ctypes.data)
    domain=np.array(strips(),dtype=float)
    results=[];failed=[];raw=bytearray();wc=Q(100000)
    for row in rows:
        a=adj(row); k=sel(a);g=domain[k]
        val=lib.minimize(g.ctypes.data,V.ctypes.data,*steps,.025,seed)
        h=np.rint(V*32768)
        if not (h.min()>=-32768 and h.max()<32768):
            failed.append(row);continue
        buf=h.astype('<i2').tobytes()
        bound=check(k.tobytes(),buf,ts)
        if bound>0:
            raw.extend(row);raw.extend(buf);wc=min(wc,bound)
        else:
            failed.append(row)
        d=a.sum(axis=1)
        results.append([int(sum(d==4)),int(sum(d==7)),val,float(bound)])
    return results,bytes(raw),failed,float(wc),time.monotonic()-start
def phase(inp,name,kind,steps,file,wt,seed,depth,workers):
    rows=Path(inp).read_bytes().splitlines();n=len(rows)
    print('start',inp,n,name,kind,steps,file,wt,seed,depth,flush=True)
    t0=time.monotonic()
    prep(file,wt,depth)
    todo=[(kind,steps,file,wt,seed,depth,rows[i:i+48]) for i in range(0,n,48)]
    rest=0;worst=1000;cpu=0;L=[]
    with mp.get_context('fork').Pool(workers) as pool,open(name+'.g6','wb') as out,open(name+'.bin','wb') as record:
        for i,(scores,raw,fail,wc,dur) in enumerate(pool.imap(process,todo)):
            cpu+=dur;rest+=len(fail);worst=min(worst,wc);record.write(raw);L+=scores
            out.writelines(y+b'\n' for y in fail)
            if i%100==99:print('step',(i+1)*48,'left',rest,'elapsed',round(time.monotonic()-t0,1),flush=True)
    print('finished',name,n,'closed',n-rest,'left',rest,'seconds',round(time.monotonic()-t0,1),'worker seconds',round(cpu,2),'min margin',worst,flush=True)
    np.save(name+'.npy',np.array(L))
    return name+'.g6'
steps=[('fast',(50,0,0),'../bulk/val.1.json',52,1,5),('fast',(120,185,90),'../bulk/val.1.json',55,3,5),('stable',(190,270,480),'../bulk/val.1.json',56,3,6),('stable',(260,380,620),'../bulk/val.1.json',48,4,6),('stable',(230,380,600),'../bulk/val.1.json',63,4,6)]
if __name__=='__main__':
    source,prefix,init,end,threads=sys.argv[1:6]
    for j in range(int(init),int(end)):
        source=phase(source,prefix+str(j),*steps[j],int(threads))
