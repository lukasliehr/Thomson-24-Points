#!/usr/bin/env bash
# Optional full count with structural checks at each order and no final filters.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/n24census.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
g++ -std=c++20 -O3 -march=native -DAUDIT "$root/Certificates/maps/census.cpp" -o "$tmp/generator"
for i in 0 1 2; do
    "$tmp/generator" 24 "$i" 3 19 > "$tmp/$i.csv" 2> "$tmp/$i.log" &
    pids[$i]=$!
done
for i in 0 1 2; do wait "${pids[$i]}"; cat "$tmp/$i.log"; done
python -B - "$tmp" "$root/Verification/census.csv" <<'PY'
import csv,sys
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
def load(path):
    out={}
    with path.open() as stream:
        r=csv.reader(stream)
        assert next(r)==['d4','d7','neither','e44','e77','both']
        for row in r:
            a,b,*counts=map(int,row)
            assert len(counts)==4 and (a,b) not in out
            out[a,b]=counts
    return out
counts=load(Path(sys.argv[2]))
parts=[load(Path(sys.argv[1])/f'{i}.csv') for i in range(3)]
assert counts.keys()==set().union(*parts)
for key,values in counts.items():
    assert values==[sum(p.get(key,[0]*4)[i] for p in parts) for i in range(4)]
total=sum(sum(v) for v in counts.values())
assert total==126234135
print(f'PASS. Complete unfiltered census, {total:,} classes, all table entries matched.')
PY
