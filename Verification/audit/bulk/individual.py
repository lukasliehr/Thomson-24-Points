"""Replay the five per-graph comparison passes with direct integer products."""
import os
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import numpy as np
from controls import PASS_PARAMETERS, parameters, table

HERE = Path(__file__).resolve().parent
LIMIT = Q("223.347074052")
INITIAL_SHA = "de326686aadbdd9eed8791b6d3a13c78587d361bb1dc96da6b683d42164e4cb7"
RECORD = np.dtype([("key","S47"), ("mat","<i2",(39,24))])
RANKS = (13,7,6,5,4,4)


def stream(file):
    rows = file.read_bytes().split(b"\n")
    assert rows[-1] == b""
    for r in rows[:-1]:
        assert len(r) == 47 and r[0] == 87 and all(63 <= c <= 126 for c in r[1:])
    return rows[:-1]


def factors(folder, index):
    file = folder/f"pass{index}.bin"
    assert RECORD.itemsize == 1919
    assert file.stat().st_size % RECORD.itemsize == 0
    return np.memmap(file, mode="r", dtype=RECORD)


def first_stream(cap, folder, requested):
    source = requested or cap/"bulk"/"replay.g6"
    if requested is not None or source.exists():
        rows = stream(source)
        print("Input from shared-pass stream")
    else:
        # The separate archive omits the input to pass 0. Interleave its two
        # ordered output lists using the positions from the recorded replay.
        where = list(map(int,(HERE/"first-split.txt").read_text().split()))
        assert where == sorted(set(where)) and all(0 <= i < 63399 for i in where)
        keys = list(factors(folder,0)["key"])
        keep = stream(folder/"pass0.g6")
        assert len(keys) == len(where) and len(keep)+len(keys) == 63399
        a, b = iter(keys), iter(keep)
        excluded = set(where)
        rows = [next(a) if k in excluded else next(b) for k in range(63399)]
        print("Input reconstructed from archived positions and keys")
    digest = sha256(b"".join(k+b"\n" for k in rows)).hexdigest()
    assert len(rows) == 63399 and digest == INITIAL_SHA
    print("Input SHA-256", digest)
    return rows


def compare(src, dst, fac, T):
    """Match the two ordered output streams, then check every omitted position."""
    keep = iter(dst)
    desired = next(keep,None)
    ids = []
    for key in src:
        if key == desired:
            desired = next(keep,None)
        else:
            ids.append(key)
    assert desired is None and len(fac) == len(ids)
    assert all(key == raw for key,raw in zip(ids,fac["key"],strict=True))
    assert len(ids) == len(src)-len(dst)
    lower = []
    a,b = np.tril_indices(24,-1)
    i,j = np.triu_indices(24,1)
    assert T.dtype == np.int64 and int(np.abs(T).max()) <= 2**28
    for start in range(0,len(ids),80):
        chunk = ids[start:start+80]
        m = len(chunk)
        keys = np.frombuffer(b"".join(chunk),dtype=np.uint8).reshape(m,47)
        assert np.all(keys[:,0] == 87) and np.all((63<=keys[:,1:]) & (keys[:,1:]<=126))
        # graph6 order equals row-major order in the strict lower triangle.
        bits = np.unpackbits((keys[:,1:]-63)[:,:,None],axis=-1)[:,:,2:].reshape(m,276)
        A = np.zeros((m,24,24),dtype=np.uint8)
        A[:,a,b] = A[:,b,a] = bits
        deg = A.sum(axis=2)
        assert np.all(bits.sum(axis=1)==66) and deg.min()>=4 and deg.max()<=7
        # All entries in this product are at most 24, including partial sums.
        tags = (A@A)[:,i,j]
        adjacent = A[:,i,j].astype(bool)
        assert np.all(tags[adjacent]==2) and tags.max()<=3
        tags[adjacent] = 4

        V = fac["mat"][start:start+m].astype(np.int64)
        gram = np.empty((m,276,6),dtype=np.int64)
        trace = (V*V).sum(axis=(1,2))
        p = 0
        for ell,nr in enumerate(RANKS):
            v = V[:,p:p+nr]
            gram[:,:,ell] = (v.transpose(0,2,1)@v)[:,i,j]
            p += nr
        assert p == 39
        # From here each row dot product has absolute sum below 2^62.
        assert np.all(np.abs(gram).sum(axis=2)+(1<<30) < 1<<34)
        value = np.empty((m,276),dtype=np.int64)
        for t in range(5):
            match = tags == t
            z = gram[match]
            if not len(z):
                continue
            q = z@np.ascontiguousarray(T[t,:,1:].T)
            q += T[t,:,0]*(1<<30)
            loss = np.minimum(0,z).sum(axis=1)
            value[match] = q.min(axis=1)+loss
        # The sum over all 276 pairs can exceed 64 bits. Convert first.
        for terms,diagonal in zip(value.tolist(),trace.tolist(),strict=True):
            numerator = sum(terms)-(diagonal<<26)
            assert type(numerator) is int
            lower.append(numerator >> 14)
    margin = Q(min(lower),1<<42)-LIMIT
    assert margin>0
    return len(lower), int(margin*10**9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap",type=Path,help="Extracted CAP directory")
    parser.add_argument("individual",type=Path,help="Extracted directory containing area/pass0.bin")
    parser.add_argument("--source",type=Path,help="Explicit input stream of 63,399 graph6 rows")
    args = parser.parse_args()
    folder = args.individual/"area"
    F = parameters(args.cap)["F"]
    src = first_stream(args.cap,folder,args.source)
    total = 0
    for k,(wt,depth) in enumerate(PASS_PARAMETERS):
        dest = folder/f"pass{k}.g6" if k<4 else args.cap/"area"/"pass4.g6"
        dst = stream(dest)
        T = np.asarray(table(F,Q(wt,100),depth,True),dtype=np.int64).reshape(5,-1,7)
        count,margin = compare(src,dst,factors(folder,k),T)
        total += count
        print("Pass",k,"excluded",count,"retained",len(dst),"minimum excess in billionths",margin,flush=True)
        src = dst
    assert len(src)==156 and total==63243
    print("PASS. All 63,243 individual exclusions and the ordered handoff to 156 rows.")


if __name__=="__main__":
    main()
