#!/usr/bin/env bash
# Install the optional direct witnesses. A local archive directory also works.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
if (( $# > 1 )); then
    echo 'Usage: bash Witnesses/fetch.sh [archive-directory]' >&2
    exit 2
fi
if [[ -e "$here/archive" || -L "$here/archive" ]]; then
    (cd "$here/archive"; sha256sum --quiet -c "$here/archive.sha256")
    echo 'PASS. All nine previously installed witness files match.'
    exit 0
fi
stage=$(mktemp -d "$here/.download.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
file=thomson24-witnesses.tar.xz
if (( $# == 1 )); then
    src=$(cd "$1" && pwd)
else
    src="$stage"
    gh release download witnesses-v1 --repo lukasliehr/Thomson-24-Points \
        --pattern "$file" --dir "$stage"
fi
(cd "$src"; sha256sum -c "$here/SHA256SUMS")
mkdir "$stage/archive"
tar -xJf "$src/$file" --no-same-owner --no-same-permissions -C "$stage/archive"
(cd "$stage/archive"; sha256sum --quiet -c "$here/archive.sha256")
mv -T "$stage/archive" "$here/archive"
echo 'PASS. Installed all nine witness files. Run bash check.sh --direct.'
