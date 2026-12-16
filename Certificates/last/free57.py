"""Price-free closure of the four possible assignment-dependent side failures."""
from advanced import *
import lzma,time,multiprocessing as mp
root=here.parent
charts={c['line']:c for c in json.loads((root/'candidateD/cuts.json').read_bytes())}
def roots():
    configs=json.loads((root/'candidateD/classes.json').read_text())
    out={}
    for i,j,typ,tests in configs:
        c=charts[i]
        for e in tests:
            if typ[e] in [8,12] and e not in c['C']:
                out[i,j,e]=typ
    assert len(out)==4
    return out
def initial(idx):
    i,j,e=idx
    typ=roots()[idx]
    c=charts[i]
    ds=[set(q['diagonals']) for q in c['assignments']]
    assert len(ds)==2
    diag=ds[j];other=ds[1-j]
    assert set(w for w,q in enumerate(typ) if not q)==diag and e in other-diag
    N,pairs,order,tri=graph(c['g6'])
    assert c['order']==[list(q) for q in order]
    assert set(c['C'])==set(range(66))-diag-other
    L=[Q('.4112') if not s else Q('.60') if s==4 else Q('.57') if p in c['C'] else Q('.54') for p,s in enumerate(typ)]
    H=[Q('.811')]*66
    H[e]=Q('.57')
    assert all(l<h for l,h in zip(L,H))
    opp=set()
    for k in diag:
        p,q=order[k];opp.add(tuple(sorted(N[p]&N[q])))
    assert len(opp)==6 and all(q not in N[p] for p,q in opp)
    return c['g6'],L,H,opp,diag-other
def leaves(idx,tree,missing,switches):
    key,L,H,opp,exclusive=initial(idx)
    def walk(name,t,lo,hi):
        possible=[j for j in exclusive if lo[j]<Q('.57')]
        if t is None:
            assert not possible,name
            switches.append(name)
            return
        if type(t)==dict:
            assert t['key']==key
            # At least one exclusive edge must be strictly below .57, or switch assignments.
            if len(possible)==1:
                k=possible[0];hi[k]=min(hi[k],Q('.57'))
            assert all(l<=h for l,h in zip(lo,hi))
            t.update(lo=lo,hi=hi,w=0)
            yield name,t,opp
            return
        if t=='missing':
            missing.append(name);return
        assert type(t)==list
        if len(t)==3:
            j,left,right=t
            cut=Q('.60')
        else:
            j,q,left,right=t
            assert q=='.535'
            cut=Q(q)
        assert type(j)==int and 0<=j<66 and lo[j]<cut<hi[j]
        a,b=lo.copy(),hi.copy()
        a[j]=b[j]=cut
        yield from walk(name+'L',left,lo.copy(),b)
        yield from walk(name+'H',right,a,hi.copy())
    yield from walk('%d/%d/%d/'%idx,tree,L,H)
def collect():
    records=json.loads(lzma.decompress((here/'free57.xz').read_bytes()))
    assert set(records)=={'%d/%d/%d'%i for i in roots()}
    tasks=[];missing=[];switches=[]
    for i in roots():
        tasks.extend(leaves(i,records['%d/%d/%d'%i],missing,switches))
    return tasks,missing,switches
def test(row):
    name,v,opp=row
    q,s=check(v,here/'boxtest',operands=opp)
    return name,q,s
def verify(n):
    start=time.monotonic();queue,missing,switches=collect()
    print('Exceptional sides',len(queue),'angular leaves',len(switches),'switches',len(missing),'gaps',missing[:4],flush=True)
    if n<=0:return
    assert not missing
    m=[]
    with mp.Pool(n) as workers:
        for name,q,s in workers.imap(test,queue):
            print(name,'margin in billionths',int(q*10**9),s,flush=True)
            assert q>0;m.append(q)
    print('PASS. Some assignment has all side products at least .57. Minimum margin in billionths',int(min(m)*10**9),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 1)
