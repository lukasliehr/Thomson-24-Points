"""Reconstruct the non-square-side threshold domains from the chart representatives."""
from ledger import graph,check,Q,here,root,mp,time,lzma,json,run_leaf
import sys
def classes():
    cuts={r['line']:r for r in json.loads((root/'candidateD/cuts.json').read_text())}
    rows=json.loads((root/'candidateD/classes.json').read_text())
    out={}
    for i,j,typ,tests in rows:
        rec=cuts[i];diag=rec['assignments'][j]['diagonals']
        key=rec['g6']
        assert sorted(diag)==[k for k,t in enumerate(typ) if not t]
        assert [typ.count(k) for k in (0,4,8,12)]==[6,24,12,24]
        for e in tests:
            if typ[e] in [8,12]:out[i,j,e]=key,typ
    assert len(out)==100
    return out
def reconstruct(path,which):
    base=classes()
    if which in [0,3]:
        l=Q('.54');h=Q('.57')
        if which==3:
            common={r['line']:r['C'] for r in json.loads((root/'candidateD/cuts.json').read_text())}
            base={key:v for key,v in base.items() if key[2] in common[key[0]]}
            assert len(base)==96
    elif which==1:
        l=Q('.57');h=Q('.60')
        base={idx:v for idx,v in base.items() if v[1][idx[2]]==8}
        assert len(base)==36
    else:
        assert which==2
        l=Q('.57');h=Q('.60')
        base={idx:v for idx,v in base.items() if v[1][idx[2]]==12}
        assert len(base)==64
    data=json.loads(lzma.decompress((here/path).read_bytes()))
    groups={e:[] for e in base};jobs=[];missing=[]
    for idx,sub,rec in data:
        assert all(type(v)==int for v in idx)
        for j,k in sub:assert type(j)==type(k)==int and 0<=j<66 and k in (0,1)
        groups[tuple(idx)].append((sub,rec))
    def visit(name,key,L,H,group):
        if not group:
            missing.append(name);return
        sub,rec=group[0]
        if not sub:
            assert len(group)==1 and rec['key']==key
            rec.update(lo=L,hi=H)
            jobs.append((name,rec))
            return
        j=sub[0][0]
        assert L[j]<Q('.60')<H[j],name
        assert all(p and p[0][0]==j for p,v in group)
        for k in (0,1):
            a,b=L.copy(),H.copy()
            (a if k else b)[j]=Q('.60')
            visit(name+('H' if k else 'L'),key,a,b,[(p[1:],v) for p,v in group if p[0][1]==k])
    for idx,(key,typ) in base.items():
        L=[Q('.4112') if not j else Q('.60') if j==4 or j==8 and which==2 else l for j in typ]
        H=[Q('.811')]*66;H[idx[2]]=h
        visit('%d/%d/%d/'%idx,key,L,H,groups[idx])
    assert len(jobs)==len(data)
    return jobs,missing
def replay(n,which):
    path=['shell57.xz','shell8.xz','shell12.xz','fixed.xz'][which]
    jobs,missing=reconstruct(path,which)
    print(path,'leaves',len(jobs),'missing',len(missing),missing[:10],flush=True)
    if n<=0:return
    assert not missing
    start=time.monotonic();m=[]
    with mp.Pool(n) as pool:
        for label,q,msg in pool.imap(run_leaf,jobs):
            print(label,'margin in billionths',int(q*10**9),msg,flush=True)
            assert q>0;m.append(q)
    print('PASS.',path,'minimum margin in billionths',int(min(m)*10**9),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':replay(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 0)
