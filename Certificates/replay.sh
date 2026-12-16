#!/usr/bin/env bash
# N=24 verification. The root check.sh prepares a private working copy.
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1
export WORKERS="${WORKERS:-8}" THREADS_PER_PART="${THREADS_PER_PART:-3}"
[[ "$WORKERS" =~ ^[1-9][0-9]*$ && "$THREADS_PER_PART" =~ ^[1-9][0-9]*$ ]] || exit 2
[[ "$N24_MODE" == direct || "$N24_MODE" == compact ]] || exit 2
python -B -c "import sys; sys.exit(0 if __debug__ and sys.byteorder=='little' else 1)"
date
time bash foundations.sh
echo '6. Two-edge obstructions and convex quadrilaterals.'
python -B candidateD/bridge.py
python -B candidateD/flags.py
time python -B last/ledger.py "$WORKERS" pairs
time python -B last/angles.py "$WORKERS"
echo '7. The side and diagonal bounds.'
time bash rim.sh
time bash opp.sh
time bash fixed.sh
time bash free57.sh
echo '8. Stationary neighborhood and supplementary inequalities.'
time python -B stationary/verify.py
python -B labelled/solid.py
time bash tested-cuts.sh
time python -B labelled/check_quartic7.py
echo '9. One comparison for all compatible labellings.'
time bash allroles.sh
echo 'PASS. All essential comparisons for the N=24 uniqueness argument verified.'
date
