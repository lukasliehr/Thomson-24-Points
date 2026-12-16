"""A label-sensitive fifth harmonic stress projected to degree six."""
from itertools import permutations,combinations
from fractions import Fraction as Q
from framechannel import P
from config import rot,act,dot
from triform import projected,B
from functools import lru_cache

K=Q(2962,1000)
W,Z=projected(5,5,6)
assert K*K*W >= B(6)*Q(45,187)
seed=(85326,41687,31330)
lab=[act(g,seed) for g in rot]
def L(i,j):return Q(dot(lab[i],lab[j]),8*dot(seed,seed))
CONSTANT=24*(K-1)*Q(1,8)
@lru_cache(None)
def rows(t):
    es=list(combinations(t,2))
    ans={}
    def add(key,x):ans[key]=ans.get(key,0)+x
    for m,(i,j) in enumerate(es):
        def share(n,v):add(tuple(n if a==m else 0 for a in range(3)),v/11)
        for n,v in P(5).items():share(n,v*K*L(i,j))
        for (u,v,w),z in Z.items():
            share(v+w,-z*L(i,j))
            share(u+w,-z*L(i,i))
            share(u+v,-z*L(i,j))
    for x,y,z in permutations(t):
        idx=[es.index(tuple(sorted(p))) for p in [(x,y),(y,z),(x,z)]]
        for e,w in Z.items():
            key=tuple(e[idx.index(i)] for i in range(3))
            add(key,-L(y,z)*w)
    return {e:v for e,v in ans.items() if v}
