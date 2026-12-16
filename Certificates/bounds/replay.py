"""Rigorous N24 global sublevel and auxiliary energy certificates."""
from verify import Face, Q, test_box, Path, display
import sys
if not __debug__: raise RuntimeError("Enable assertions")
U=Q(223347074052,10**9)
def verify(name,exe,budget=Q(1,10**7)):
 f=Face(name)
 assert f.n==24 and f.box[1][1]>=Q(811,1000)
 raw=f.C*f.c-f.n*sum(f.Z)
 print('Witness',name,'split at',f.box[0][1],'raw',display(raw))
 L=[]
 for j in range(4):
  P,D=f.polynomial(j)
  v,n=test_box([j],P+budget,D,exe)
  L.append(v+budget)
  print('class',j,'loss',L[-1],'nodes',n,flush=True)
 a,b,c,d=f.linear
 floor=raw-f.C*max(L)-d
 print('unweighted bound',display(floor),'linear',a,b,c)
 return floor,a,b,c,L,f
def main():
 exe=Path(sys.argv[1] if len(sys.argv)>1 else 'bern').resolve()
 B,a,b,c,L,f=verify('base.json',exe)
 assert a==b==c==0 and B>Q(2233385273,10**7) and U-B<Q(855,10**5)
 print('PASS. Minimum energy strictly above',int(B*10**7),'/10^7. Gap to trial ceiling below',int((U-B)*10**7)+1,'/10^7.')
if __name__=='__main__':main()
