#!/usr/bin/env bash
# Cross-checks using alternative implementations. The main entry point is check.sh.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1 MKL_NUM_THREADS=1
root=$(cd "$(dirname "$0")/.." && pwd)
d="$root/Verification/audit"
c="$root/Certificates"
i=${1:-"$root/Witnesses/archive"}
[[ $# -le 1 ]] || exit 2
(cd "$c" && sha256sum --quiet -c SHA256SUMS)
python -B "$d/geometry/census.py"
python -B "$d/geometry/crossings.py" "$c"
python -B "$d/bulk/face.py" "$c"
python -B "$d/bulk/compare_tables.py" "$c"
if [[ -f "$i/area/pass0.bin" ]]; then
    (cd "$i" && sha256sum --quiet -c "$root/Witnesses/archive.sha256")
    python -B "$d/bulk/individual.py" "$c" "$i"
elif [[ $# -eq 1 ]]; then
    echo 'Requested individual witnesses are missing.' >&2
    exit 1
else
    echo 'Skipping the optional stored-factor comparison. See Witnesses/README.md.'
fi
python -B "$d/terminal.py" "$c" --shell .60,.57,.57 --expect 223.346429715121538322
echo 'PASS. All selected audit calculations completed.'
