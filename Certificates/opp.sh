#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python -B candidateD/diagonals.py
time python -B last/opposites.py "${WORKERS:-5}"
