#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python -B candidateD/classes.py
time python -B last/orbit.py "${WORKERS:-5}" 3
