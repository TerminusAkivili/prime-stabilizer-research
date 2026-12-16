#!/usr/bin/env bash
# A smaller, standalone verification of the new algebraic arguments.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/verify_bridges.sh /path/to/mathlib' >&2; exit 2; fi
lib="$(cd "$1" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for m in StrangePlan StrangePhase StrangeComplex StrangeFourier StrangeCubic StrangeLift StrangeClassify \
    SevenGame SevenBits SevenFlags SevenFlagData SevenSieve SevenLinear SevenOdd SevenAxis \
    SevenSites SevenCoreReduction SevenGram; do
  cp "$here/lean/$m.lean" "$tmp/"
done
"${PYTHON:-python3}" -B "$here/script/audit_sources.py" "$lib" "$tmp"
