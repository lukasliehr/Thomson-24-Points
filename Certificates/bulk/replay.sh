#!/usr/bin/env bash
# The three input files must come from the exhaustive census. No omissions allowed.
set -euo pipefail
cd "$(dirname "$0")"
python -B face.py val.1.json
for name in main harder long2; do python -B tables.py "$name"; done
for i in 0 1 2; do
    ( set -e
      ./fast main.dat ../maps/valid.$i.g6 first$i.g6 "${THREADS_PER_PART:-2}"
      ./extra harder.dat first$i.g6 second$i.g6 "${THREADS_PER_PART:-2}"
      ./extra long2.dat second$i.g6 third$i.g6 "${THREADS_PER_PART:-2}"
    ) > "check$i.log" 2>&1 &
    pid[$i]=$!
done
for i in 0 1 2; do wait "${pid[$i]}"; cat "check$i.log"; done
cat third{0,1,2}.g6 > replay.g6
# Verify the full ordered handoff to the graph-specific passes.
echo 'de326686aadbdd9eed8791b6d3a13c78587d361bb1dc96da6b683d42164e4cb7  replay.g6' | sha256sum -c -
echo 'PASS. All census records either excluded by verified factors or sent to the next stage.'
