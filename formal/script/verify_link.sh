#!/usr/bin/env bash
# Recheck the logical spectrum and its signed extension trials.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/verify_link.sh /path/to/mathlib' >&2; exit 2; fi
lib="$(cd "$1" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for m in SevenAction SevenAxis SevenBits SevenComplete SevenCoreReduction \
    SevenCores SevenCover SevenDecoderTest SevenFlagAudit SevenFlagData \
    SevenFlags SevenGame SevenGram SevenHints SevenInterpolation \
    SevenLinear SevenLink SevenLogical SevenMatrix SevenMoment \
    SevenMoment0 SevenMoment1 SevenMoment2 SevenMoment3 SevenMomentAll \
    SevenNecessary SevenOdd SevenPairs SevenProduct SevenProjection \
    SevenSecond SevenSieve SevenSites SevenTensor SevenThird \
    SevenUniversal; do
  cp "$here/lean/$m.lean" "$tmp/"
done
"${PYTHON:-python3}" -B "$here/script/audit_sources.py" "$lib" "$tmp"
