#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
time python -B labelled/check.py labelled/final24.xz 2000 --mode d54 --stationary --all-roles --anglecap --shell .60,.57,.57
