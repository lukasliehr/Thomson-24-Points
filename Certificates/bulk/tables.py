"""Generate universal dyadic lower bounds. No numerical packages."""
import json,sys,math
from fractions import Fraction as Q
from pathlib import Path
import table
if not __debug__:raise RuntimeError('Assertions required')
def domains():
    x,y=Q('.4112'),Q('.811')
    return [(Q(-1) if not c else 2*c*x*x/(1+(c-1)*y)-1,[Q('.268'),Q('.514')][c] if c<2 else Q('.54')) for c in range(8)]+[(x,y)]
def poly(weight,z):
    p=[Q(1)]+[Q(0)]*13
    a,b=[Q(1)],[Q(39,21),Q(-50,21)]
    for c in z:
        for i,v in enumerate(a):p[2*i+1]+=Q(c,10**12)*weight*v
        h=[Q(0)]*(len(b)+1)
        for i,v in enumerate(b):
            h[i]+=Q(78,21)*v;h[i+1]-=Q(100,21)*v
        for i,v in enumerate(a):h[i]-=v
        a,b=b,h
    return p
def make(depth,weight,file='val.1.json'):
    rows=[]
    z=json.loads(Path(file).read_text())['F']
    assert len(z)==7 and all(type(t)==int for t in z) and weight>=0
    for i,(l,r) in enumerate(domains()):
        a=Q(table.chord(r),10**9);b=Q(table.chord(l)+1,10**9)
        assert 0<a<=b and a*a<=2-2*r and 2-2*l<=b*b
        P=table.polynomials(6)
        if i==8:P[0]=poly(weight,z)
        terms=[table.parts(table.bernstein(p,a,b,13),depth) for p in P+[[0,1]]]
        row=[]
        for block in zip(*terms,strict=True):
            for vals in zip(*block,strict=True):
                assert vals[-1]>0
                q=tuple(int((x*(1<<23))//vals[-1]) for x in vals[:-1])
                assert max(map(abs,q))<(1<<26)
                row.append(q)
        assert len(row)==14*(1<<depth)
        rows+=row
    return rows
def write(name):
    model=json.loads(Path(name+'.json').read_text())
    w=Q(model['weight'],10**6)
    with open(name+'.dat','w') as f:
        print(model['weight'],*model['uniform'],file=f)
        for row in model['mat']:print(*row,file=f)
        for d in [3,5]:
            for row in make(d,w):print(*row,file=f)
if __name__=='__main__':write(sys.argv[1])
