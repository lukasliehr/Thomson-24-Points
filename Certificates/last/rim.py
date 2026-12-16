"""Price-free angular exclusions for any of the 24 edges bordering a square."""
from ledger import graph,check,Q,here,root,mp,time,lzma,json,run_leaf
from itertools import combinations
def roots0():
    cuts={row['line']:row for row in json.loads((root/'candidateD/cuts.json').read_text())}
    edges=json.loads((root/'candidateD/edges.json').read_text())
    out={}
    for i,j,A,tests in edges:
        rec=cuts[i];diag=rec['assignments'][j]['diagonals']
        key=rec['g6']
        N,pairs,order,tri=graph(key)
        boundary=set()
        for d in diag:
            u,v=order[d]
            for k in N[u]&N[v]:
                for t in (u,v):boundary.add(order.index(tuple(sorted((t,k)))))
        assert sorted(boundary)==A and len(A)==24
        assert not boundary.intersection(diag)
        for e,q,deg in tests:
            assert q==int(e in A)
            if q:out[i,j,e]=key,diag
    assert len(out)==64
    return out
def reconstruct():
    base=roots0()
    data=json.loads(lzma.decompress((here/'rim.xz').read_bytes()))
    groups={e:[] for e in base};jobs=[]
    for idx,sub,rec in data:
        assert all(type(v)==int for v in idx)
        for j,k in sub:assert type(j)==type(k)==int and 0<=j<66 and k in (0,1)
        groups[tuple(idx)].append((sub,rec))
    def visit(name,key,L,H,group):
        assert group,name
        sub,rec=group[0]
        if not sub:
            assert len(group)==1 and rec['key']==key
            rec.update(lo=L,hi=H)
            jobs.append((name,rec))
            return
        j=sub[0][0]
        assert L[j]<Q('.60')<H[j]
        assert all(p and p[0][0]==j for p,v in group)
        for k in (0,1):
            a,b=L.copy(),H.copy()
            (a if k else b)[j]=Q('.60')
            visit(name+('H' if k else 'L'),key,a,b,[(p[1:],v) for p,v in group if p[0][1]==k])
    for idx,(key,diag) in base.items():
        L=[Q('.4112') if j in diag else Q('.54') for j in range(66)]
        H=[Q('.811')]*66;H[idx[2]]=Q('.60')
        visit('%d/%d/%d/'%idx,key,L,H,groups[idx])
    assert len(jobs)==len(data)
    return jobs
def replay(n):
    jobs=reconstruct()
    print('Verified square-side coverage. Roots',len(roots0()),'leaves',len(jobs),flush=True)
    if n<=0:return
    start=time.monotonic();m=[]
    with mp.Pool(n) as pool:
        for label,q,msg in pool.imap(run_leaf,jobs):
            print(label,'margin in billionths',int(q*10**9),msg,flush=True)
            assert q>0;m.append(q)
    print('PASS. Each square side product exceeds .60. Minimum margin in billionths',int(min(m)*10**9),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
    import sys
    replay(int(sys.argv[1]) if len(sys.argv)>1 else 1)
