#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/proof"
python -B verify.py mixed9_.516_.54.json ../../bounds/bern
python -B verify.py 5210-8110-9f.json ../../bounds/bern
python -B verify.py mixed9_.509_.542.json ../../bounds/bern
python -B block.py
