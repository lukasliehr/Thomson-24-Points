#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
[[ "${WORKERS:-6}" =~ ^[1-9][0-9]*$ ]]
time python -B last/free57.py "${WORKERS:-6}"
