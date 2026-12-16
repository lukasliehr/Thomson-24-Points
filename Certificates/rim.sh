#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python -B candidateD/edges.py
time python -B last/rim.py "${WORKERS:-5}"
