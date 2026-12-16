#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
date
python -B labelled/check_channels.py
python -B forcecuts/verify.py
python -B labelled/checksolid.py
echo 'PASS. Frame, force and solid-angle inequalities verified.'
date
