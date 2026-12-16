#!/bin/bash
# First five stages. Run on a fresh copy via the root check.sh.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1
date
{
    g++ -O3 -std=c++20 bounds/ref/bern.cpp -o bounds/bern
    g++ -O3 -std=c++20 -march=native -DGEOMETRIC -DOUTPUT maps/census.cpp -o maps/generate
    for name in fast extra; do
        g++ -std=c++20 -Wall -O3 -funroll-loops -fopenmp -march=native -mprefer-vector-width=512 "bulk/$name.cpp" -o "bulk/$name"
    done
    g++ -std=c++20 -O3 -march=native -fPIC -shared area/check_bound.cpp -o area/check_bound.so
    if [[ "$N24_MODE" == compact ]]; then bash area/build.sh; fi
    bash last/build.sh
}
echo '1. Analytic premises and the candidate.'
python -B local/check.py
(cd pair && python -B check.py 24)
python -B moments/check_occ.py moments/occupancy4.json moments/occupancy5.json bounds/bern
(cd bounds && python -B faces.py h54.json ./bern)
bash dimer/replay.sh
python -B geometry/check_angles.py
python -B geometry/check_nonedge.py
python -B degree/check.py
bash maps/check.sh
echo '2. Generating admissible triangulations.'
{
  for i in 0 1 2;do
    maps/generate 24 "$i" 3 19 "maps/valid.$i.g6" > "maps/new.$i.csv" 2> "maps/new.$i.log" &
    pids[$i]=$!
  done
  for i in 0 1 2; do wait "${pids[$i]}"; tail -1 "maps/new.$i.log"; done
}
(cd maps; sha256sum -c streams.sha256)
echo '3. Shared factors.'
time bash bulk/replay.sh
echo '4. Individual factors.'
if [[ "$N24_MODE" == direct ]]; then
    (cd area; time python -B certify.py pass)
else
    (cd area; time python -Bu targeted.py ../bulk/replay.g6 regen 0 5 "${WORKERS:-6}")
    (cd area; time python -B certify.py regen)
    for i in 0 1 2 3 4; do sha256sum "area/regen$i.bin"; done
fi
echo '5. Residual triangulations and all single-edge obstructions.'
python -B candidateD/blocking.py
time python -B last/ledger.py "${WORKERS:-6}" other single
echo 'PASS. All but seven hulls excluded. All common side edges on these hulls are retained.'
date
