"""One marked unchosen diagonal. A weighted Cauchy inequality supplies the charge."""
from linear import *
import multiprocessing as mp,time,lzma
root=here.parent
def make_tests():
    reps=json.loads((root/'candidateD/diagonals.json').read_bytes())
    charts={r['line']:r for r in json.loads((root/'candidateD/cuts.json').read_bytes())}
    assert len(reps)==20
    # Only the two ambiguous hulls enter the exceptional-side comparison.
    reps=[r for r in reps if r[0] in (132,148)]
    assert len(reps)==6
    work=[]
    data=json.loads(lzma.decompress((here/'opposites.xz').read_bytes()))
    for v,(i,j,k) in zip(data,reps,strict=True):
        row=charts[i];diag=row['assignments'][j]['diagonals']
        key=row['g6'];N,pairs,order,tri=graph(key)
        assert k in diag and v['key']==key
        A=set()
        for d in diag:
            u,z=order[d]
            for w in N[u]&N[z]:
                for t in (u,z):A.add(order.index(tuple(sorted((t,w)))))
        assert len(A)==24 and A.isdisjoint(diag)
        v.update(lo=['.4112' if r in diag else '.60' if r in A else '.54' for r in range(66)],hi=['.811']*66)
        work.append(((i,j,k),v))
    return work
def test(item):
    idx,v=item
    q,s=check(v,here/'boxtest',marked=(idx[2],Q('.10'),Q('.12'),Q('.84')))
    assert q>0,(idx,q)
    return idx,q,s
def verify(threads):
    start=time.monotonic();m=[]
    with mp.Pool(threads) as workers:
        for idx,q,s in workers.imap(test,make_tests()):
            print(idx,'margin in billionths',int(q*10**9),s,flush=True)
            m.append(q)
    print('PASS. Unchosen square diagonals above .10 on the two ambiguous hulls. Minimum margin in billionths',int(min(m)*10**9),'seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 1)
