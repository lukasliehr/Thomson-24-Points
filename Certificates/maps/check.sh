#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python -B geometry.py
python -B check_twin.py
python -B gaps.py
if [[ "${1:-}" = files ]]; then
   sha256sum -c streams.sha256
fi
