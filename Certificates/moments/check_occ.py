"""Rigorous angular covering certificate for stationary N=24 below the known upper bound."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'bounds'/'ref'))
from check import X,Y,Z,one,Q,leg,cheb,gram,test_box
from check_cross import eval_cheb,positive,sqrt_outer

def verify(data,executable,num):
    c=Q(data['c'],100000)
    threshold=Q(data['a'],100000)
    assert 0<threshold<c<=1
    sign=data['sign']
    assert num==data['number'] and sign==(1 if num==4 else -1) and num in (4,5)
    lam=Q(data['charge'],data['den'])
    assert lam>=0
    den=data['den']
    def parse(v):return [Q(x,den) for x in v]
    G=[gram(v,len(v),den) for v in data['G']]
    F=parse(data['F'])
    z=parse(data['z'])
    assert min(z)>=0 and len(z)<=24 and len(F)<=24
    assert 1<=len(G)<=13 and all(1<=len(m)<=13-k for k,m in enumerate(G))
    assert len(data['radial'])==2
    slots=[(Q(-1),threshold),(threshold,c)]
    def coord(x):return (2*x+1-c)/(1+c)
    U=Q(223347074052,10**9)
    target=U/276+Q(1,10**7)
    for (a,b),coef in zip([(Q(-1),Q(35,100)),(Q(35,100),Q(811,1000))],data['radial']):
        L=sqrt_outer(2-2*b,False)
        R=sqrt_outer(2-2*a,True)
        Xs=(2-X**2-a-b)/(b-a)
        fp,fq=map(parse,coef)
        assert len(fp)<=25 and len(fq)<=24
        eps=Q(1,10**7)
        n=positive(1-X*(eval_cheb(Xs,fp)-eps),L,R)
        n+=positive(1-X**3*(eval_cheb(Xs,fq)-eps),L,R)
        n+=positive(X**3*(eval_cheb(Xs,fq)+eps)-1,L,R)
        t=a+(b-a)*Z
        for i,j in [(0,0),(0,1),(1,1)]:
            u=slots[i][0]+(slots[i][1]-slots[i][0])*X
            v=slots[j][0]+(slots[j][1]-slots[j][0])*Y
            H=cheb(coord(u),12)
            J=cheb(coord(v),12)
            s=t-u*v
            p=1-u*u
            q=1-v*v
            D=p*q-s*s
            T=[one,s]
            P=eval_cheb(2*Z-1,fp)-eps-target
            P+=eval_cheb(2*Z-1,fq)*((v-u*t)*eval_cheb(coord(u),F)+(u-v*t)*eval_cheb(coord(v),F))
            P-=2*eps*sum(map(abs,F))
            P+=lam*sign*(i+j-Q(num,12))
            P-=sum(w*(y+Q(1,23)) for w,y in zip(z,leg(t,len(z))[1:]))
            for k,M in enumerate(G):
                if k>=2:T.append(2*s*T[-1]-p*q*T[-2])
                def form(A,B):return sum(A[i]*sum(coef*B[j] for j,coef in enumerate(row)) for i,row in enumerate(M))
                P-=2*T[k]*form(H,J)+(p**k*form(H,H)+q**k*form(J,J))*Q(1,23)
            loss,nodes=test_box([num,'/',int(1000*b),'/',i,j],P,D,executable)
            print('radial pieces',n,'nodes',nodes,'loss',loss,flush=True)
            assert 276*(target-loss)>U
    return c,threshold
if __name__=="__main__":
    exe=Path(sys.argv[3]).resolve()
    c4,t4=verify(json.loads(Path(sys.argv[1]).read_text()),exe,4)
    c5,t5=verify(json.loads(Path(sys.argv[2]).read_text()),exe,5)
    c=min(c4,c5)
    assert c>=Q(21,25) and t4>=t5
    b=Q(811,1000)
    assert c*c*(5-3*b)>1+b
    print(f'PASS. Every cap center has product above {c}. All hull edges have product above {2*c*c-1}. Minimum degree at least four.')
