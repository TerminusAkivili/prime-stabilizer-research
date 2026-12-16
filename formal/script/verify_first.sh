#!/usr/bin/env bash
# Recompute chart placements, all decoders and first-measurement maxima.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo 'Usage: bash script/verify_first.sh /path/to/mathlib [/path/to/release]' >&2
  exit 2
fi
lib="$(cd "$1" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python="${PYTHON:-python3}"
if [[ $# == 2 ]]; then
  mkdir "$tmp"/{lean,script}
  cp "$here/script/emitFirst.py" "$tmp/script/"
  "$python" -B "$tmp/script/emitFirst.py" "$2"
  cmp "$tmp/lean/SevenFirstAudit.lean" "$here/lean/SevenFirstAudit.lean"
  echo "byte-identical SevenFirstAudit"
fi
for m in SevenGame SevenBits SevenFlags SevenFlagData SevenSieve SevenFlagAudit SevenSlices \
    SevenSliceAudit SevenAchieve SevenFirst SevenPaths SevenFirstAudit SevenPlaced SevenOptimum; do
  cp "$here/lean/$m.lean" "$tmp/"
done
"$python" -B "$here/script/audit_sources.py" "$lib" "$tmp"
