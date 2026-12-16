"""Apply the already verified chart map and check the upper bound on square angles."""
from ledger import *
def items():
    flags=json.loads((root/'candidateD/flags.json').read_text())[1]
    cuts={r['line']:r for r in json.loads((root/'candidateD/cuts.json').read_text())}
    return flags,cuts
def bundle():
    flags,cuts=items()
    data=[]
    for name in flags:
        path=here/'corners'/('c%d_%d_%d_%d.json'%tuple(name))
        rec=json.loads(path.read_bytes())
        data.append({k:rec[k] for k in ('key','B','lam','share','co','cf','tol','M','w')})
    (here/'corners.xz').write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode()))
def test(item):
    sector,addr,rec=item
    q,s=check(rec,here/'boxtest',sector=sector)
    return addr,q,s
def verify(threads):
    flags,cuts=items()
    data=json.loads(lzma.decompress((here/'corners.xz').read_bytes()))
    tasks=[]
    for addr,rec in zip(flags,data,strict=True):
        i,l,k,v=addr
        row=cuts[i];diag=row['assignments'][l]['diagonals']
        assert rec['key']==row['g6'] and k in diag
        rec.update(lo=['.4112' if j in diag else '.54' for j in range(66)],hi=['.811']*66)
        tasks.append(((k,v),addr,rec))
    t=time.monotonic();margins=[]
    with mp.Pool(threads) as pool:
        for addr,q,s in pool.imap(test,tasks):
            margins.append(q)
            print(addr,'margin in billionths',int(q*10**9),s,flush=True)
    assert min(margins)>0
    a,b=Q('.4112'),Q('.811')
    # A corner not incident to the chosen diagonal is an angle in a single D face.
    # cos(phi)>-.8>cos(2.68), and cos(2.68)>-.897.
    assert (a-b*b)>-Q('.8')*(1-b*b)
    def cs(n):return sum((-1)**i*Q('2.68')**(2*i)/math.factorial(2*i) for i in range(n+1))
    assert -Q('.897')<cs(9)<cs(10)<-Q('.8')
    print('PASS. All square angles below 2.68.',len(margins),'cases. Minimum margin in billionths',int(min(margins)*10**9),'seconds',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='pack':bundle()
    else:verify(int(sys.argv[1]))
