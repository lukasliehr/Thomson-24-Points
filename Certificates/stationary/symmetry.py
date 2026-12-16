"""A permutation basis and a positive-definiteness test using octahedral symmetry."""
from itertools import combinations_with_replacement
from pathlib import Path
from array import array
import lzma, sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"local"))
from check import O, act

m = 72
variables = range(m)
pairs = list(combinations_with_replacement(variables, 2))
pid = {p: m+i for i, p in enumerate(pairs)}
pid.update({(b,a): pid[a,b] for a,b in pairs})
n = m+len(pairs)
scale = 2**27
margin = 2**14  # units of 1/scale


def action(g):
    v = [3*O.index(act(g,h))+a for h in O for a in range(3)]
    p = v+[pid[v[i],v[j]] for i,j in pairs]
    assert sorted(p) == list(range(n))
    return p


actions = list(map(action, O))
leaders = [i for i in range(n) if min(p[i] for p in actions) == i]


def read(name="gram.xz"):
    raw = lzma.decompress(Path(__file__).with_name(name).read_bytes())
    records = array("i")
    assert records.itemsize == 4
    records.frombytes(raw)
    if sys.byteorder != "little":
        records.byteswap()
    assert len(records) == n*len(leaders)
    G = [None]*n
    for a,i in enumerate(leaders):
        row = list(records[n*a:n*(a+1)])
        for p in actions:
            image = [0]*n
            for j,k in enumerate(p):
                image[k] = row[j]
            if G[p[i]] is None:
                G[p[i]] = image
            else:
                assert G[p[i]] == image
    assert all(G[i][j] == G[j][i] for i in range(n) for j in range(i))
    return G


def positive(A):
    # Each step replaces the Schur complement by a smaller integer matrix.
    n = len(A)
    for k in range(n):
        diag = A[k][k]
        assert diag > 0, (n,k,diag)
        for i in range(k+1,n):
            row = A[i]
            w = row[k]
            for j in range(k+1,i+1):
                row[j] -= (w*A[j][k])//diag
            row[i] -= n-k


def signed_basis(flip, swap):
    # H consists of signed permutations preserving the unoriented third axis.
    group = []
    for g,p in zip(O,actions):
        if abs(g[2]) == 3:
            eps = (flip if g[2] < 0 else 1)*(swap if abs(g[0]) == 2 else 1)
            group.append((p,eps))
    assert len(group) == 8
    for i in range(n):
        if i != min(p[i] for p,_ in group):
            continue
        v = {}
        for p,e in group:
            v[p[i]] = v.get(p[i],0)+e
        if v[i]:
            yield v


def verify_positive(G):
    # Require G/scale > I/8192 on all four signed subspaces.
    for flip in (1,-1):
        for swap in (1,-1):
            basis = list(signed_basis(flip, swap))
            A = []
            for i,v in enumerate(basis):
                row = []
                for j in range(i+1):
                    q = sum(a*b*G[x][y] for x,a in v.items() for y,b in basis[j].items())
                    if i == j:
                        q -= margin*sum(a*a for a in v.values())
                    row.append(q)
                A.append(row)
            positive(A)
            print("Integer Schur test",flip,swap,"dimension",len(A),flush=True)


if __name__ == "__main__":
    verify_positive(read())
