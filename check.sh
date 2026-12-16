#!/usr/bin/env bash
# Run from any directory. The working tree stays read-only.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
  "")       [[ $# == 0 ]] || exit 2; N24_MODE=compact ;;
  --direct) [[ $# -le 2 ]] || exit 2; N24_MODE=direct ;;
  --local)  [[ $# == 1 ]] || exit 2; N24_MODE=local ;;
  *) echo 'Usage: bash check.sh [--local | --direct [witness-directory]]' >&2; exit 2 ;;
esac
export N24_MODE PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
unset PYTHONPATH
python -B -c 'import sys; sys.exit(0 if __debug__ and sys.byteorder=="little" else "Enable assertions and use a little-endian host")'
echo "Thomson N=24, $N24_MODE verification"
sha256sum "$root/Certificates/SHA256SUMS" | cut -d' ' -f1
work=$(mktemp -d "${TMPDIR:-/tmp}/thomson24.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
(
  cd "$root/Certificates"
  # Copy just the sources and data in the manifest, excluding local build files.
  cut -c67- SHA256SUMS | tr '\n' '\0' | xargs -0 cp --parents -t "$work" --
)
(cd "$work"; sha256sum --quiet -c "$root/Certificates/SHA256SUMS")
if [[ "$N24_MODE" == direct ]]; then
  input=${2:-"$root/Witnesses/archive"}
  if [[ ! -d "$input" ]]; then
    echo 'Missing direct witnesses. Run bash Witnesses/fetch.sh or give their directory.' >&2
    exit 1
  fi
  (cd "$input"; cut -c67- "$root/Witnesses/archive.sha256" | tr '\n' '\0' | xargs -0 cp --parents -t "$work" --)
  (cd "$work"; sha256sum --quiet -c "$root/Witnesses/archive.sha256")
fi
cd "$work"
if [[ "$N24_MODE" == local ]]; then
  python -B local/check.py
  python -B stationary/verify.py
  echo 'PASS. Local results only. Global coverage requires a complete replay.'
else
  bash replay.sh
fi
