"""Derive the domains and verify a complete binary tree for every necessary comparison."""
from check import *
import multiprocessing as mp
import time,lzma
root=here.parent
def roots():
    keys=(root/'area/pass4.g6').read_text().splitlines()
    cuts=json.loads((root/'candidateD/cuts.json').read_bytes())
    assert len(keys)==156 and len(cuts)==7
    rows={r['line']:r for r in cuts}
    assert sorted(rows)==[14,37,67,88,106,132,148]
    other={};single={};pairs={}
    for i,key in enumerate(keys,1):
        if i not in rows:
            other[i,-1,-1]=(key,[])
            continue
        r=rows[i]
        assert key==r['g6']
        assert r['order']==[list(e) for e in graph(key)[2]]
        for e,n in r['singles']:
            assert e in r['C']
            single[i,e,-1]=(key,[])
        for e,f,n in r['pairs']:
            assert e in r['U'] and f in r['V']
            pairs[i,e,f]=(key,r['C'])
    assert (len(other),len(single),len(pairs))==(149,143,9)
    return dict(other=other,single=single,pairs=pairs)
def inputs(name,expected):
    tasks=[]
    groups={edge:[] for edge in expected}
    data=json.loads(lzma.decompress((here/(name+'.xz')).read_bytes()))
    for i,e,f,path,v in data:
        assert all(type(j)==int for j in (i,e,f))
        assert isinstance(path,list)
        for j,k in path:
            assert type(j)==type(k)==int and 0<=j<66 and k in (0,1)
        groups[i,e,f].append((path,v))
    def walk(addr,key,L,H,leaves):
        assert leaves,addr
        path,rec=leaves[0]
        if not path:
            assert len(leaves)==1 and rec['key']==key
            if type(rec['M'])==int:rec['M']=[[rec['M']]*3 for _ in range(66)]
            rec.update(lo=L,hi=H,w=0)
            tasks.append((addr,rec))
            return
        j=path[0][0]
        assert L[j]<Q('.60')<H[j],(addr,j)
        assert all(p and p[0][0]==j for p,v in leaves)
        for k in (0,1):
            A,B=L.copy(),H.copy()
            if k:A[j]=Q('.60')
            else:B[j]=Q('.60')
            walk(addr+('h' if k else 'l'),key,A,B,[(p[1:],v) for p,v in leaves if p[0][1]==k])
    for case,(key,strong) in expected.items():
        i,e,f=case
        N,_,edges,_=graph(key)
        L=[Q('.4112')]*66;H=[Q('.811')]*66
        for j in strong:L[j]=Q('.54')
        for j in (e,f):
            if j<0:continue
            H[j]=Q('.54')
            x,y=edges[j]
            for z in N[x]&N[y]:
                for a in (x,y):L[edges.index(tuple(sorted((a,z))))]=Q('.54')
        assert all(l<h for l,h in zip(L,H))
        walk('%d/%d/%d/'%case,key,L,H,groups[case])
    assert len(tasks)==len(data)
    return tasks
def run_leaf(item):
    addr,rec=item
    q,s=check(rec,here/'boxtest')
    assert q>0,(addr,q)
    return addr,q,s
def verify(threads,names):
    blocks=roots()
    for name in names:
        t=time.monotonic()
        tasks=inputs(name,blocks[name])
        print('Block',name,'verified cover for',len(blocks[name]),'roots with',len(tasks),'leaves',flush=True)
        if threads<=0:continue
        margins=[];u=f=0
        with mp.Pool(threads) as workers:
            for a,q,s in workers.imap(run_leaf,tasks):
                margins.append(q);u+=int(s.split()[2]);f+=int(s.split()[-1])
                print(a,'margin in billionths',int(q*10**9),s,flush=True)
        print('PASS',name,'leaves',len(margins),'univariate nodes',u,'face nodes',f,'minimum margin in billionths',int(min(margins)*10**9),'seconds',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    verify(int(sys.argv[1]),sys.argv[2:] or ['other','single','pairs'])
