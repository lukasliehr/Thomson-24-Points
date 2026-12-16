"""Global constraint on the numbers of threshold pairs and triangles."""
from replay import *
def prove(name,exe,pre):
 B,a,b,c,L,f=verify(name,exe,pre)
 # Prove d<=9 via the four corners, no geometric graph assumptions needed.
 q=f.box[0][1]
 r=Q(811,1000)
 assert q=={"h54.json":Q(27,50),"h50.json":Q(1,2)}[Path(name).name]
 for u in (q,r):
  for v in (q,r):
   assert 200**2*(r-u*v)**2<161**2*(1-u*u)*(1-v*v)
 # cos(pi/5) = (1 + sqrt(5))/4 > 161/200.
 # E + a m + b T + c W >= raw-d-sum N_j L_j
 # N_2 <= W <= 24 * binom(9,2). All remaining classes use the largest other loss.
 rest=max(L[0],L[1],L[3])
 loss=2024*rest+24*36*max(Q(0),L[2]-rest)
 B+=f.C*max(L)-loss
 # If H=T-2m+88>=1, T>=2m-87.
 assert b<0
 cost=max(Q(0),a+2*b)*108-87*b+max(c,Q(0))*24*36
 print('margin over trial assuming H>=1',display(B-cost-U),'theta',q,flush=True)
 assert B>U+cost
 print('PASS. T-2m+88 <= 0.')
if __name__=='__main__':prove(sys.argv[1],Path(sys.argv[2] if len(sys.argv)>2 else 'bern').resolve(),Q(1,10**7))
