#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dest=$(realpath -m "${1:-$PWD/metamath-work}")
mkdir -p "$dest"
cd "$dest"
archive=rovgrid-metamath.tar.gz
expected=42de49b92c7fb31a4ebf41ddb1e3b6fbf3b9acc6a5a2d846e7bd0893395a9508
verify() { printf '%s  %s\n' "$expected" "$1" | sha256sum -c -; }
if [[ ! -f "$archive" ]]; then
  python3 -m gdown "11CXH4zT_md3_BNy8L3y39DPybTmxbLBO" -O "$archive.partial"
  verify "$archive.partial"
  mv "$archive.partial" "$archive"
fi
verify "$archive"
if [[ ! -d rovgrid-metamath ]]; then
  tar -xzf "$archive"
fi
cd rovgrid-metamath
if [[ ! -f .takeover-v2 ]]; then
  sha256sum -c SHA256SUMS > "$dest/original-checksums.log"
  patch -p1 --dry-run < "$here/takeover.patch"
  patch -p1 < "$here/takeover.patch"
  touch .takeover-v2
fi
export ROVGRID_PRIORITY="$here/priority-top12.idx"
export ROVGRID_RETRY_PASS3="${ROVGRID_RETRY_PASS3:-1}"
export PAR="${PAR:-1}" PART="${PART:-40}"
if [[ "${FETCH_ONLY:-0}" == 1 ]]; then exit 0; fi
exec bash run.sh
