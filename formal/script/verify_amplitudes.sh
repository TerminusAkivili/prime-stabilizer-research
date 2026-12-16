#!/usr/bin/env bash
# Standalone four-input optimization and decoder audit.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/verify_amplitudes.sh /path/to/mathlib' >&2; exit 2; fi
lib="$(cd "$1" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for m in StrangePlan StrangePhase StrangeComplex StrangeBorn StrangeSmall \
    FourSearch FourTypes FourCatalog FourPredicate FourBorn FourPart{0..7} FourMenu FourOptimal \
    SevenGame SevenBits SevenFlags SevenFlagData SevenSlices SevenSliceAudit; do
  cp "$here/lean/$m.lean" "$tmp/"
done
"${PYTHON:-python3}" -B "$here/script/audit_sources.py" "$lib" "$tmp"
