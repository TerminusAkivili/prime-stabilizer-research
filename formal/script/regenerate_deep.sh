#!/usr/bin/env bash
# Rebuild every generated module in the extended calculation without using
# any project objects or the base unoptimized decision graphs.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/regenerate_deep.sh /path/to/release' >&2; exit 2; fi
dep="$(cd "$1" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{script,lean,frozen/deposit/data}
cp "$dep/data/seven_bounds.csv" "$out/frozen/deposit/data/"
cp "$here"/script/{emitThree,emitFlags,emitSieve,emitCases,emitMoment,emitCoverage,emitSection}.py "$out/script/"
cd "$out"
export PYTHONDONTWRITEBYTECODE=1
python="${PYTHON:-python3}"
for gen in emitThree emitFlags emitSieve emitCases emitMoment emitCoverage emitSection; do
  "$python" "script/$gen.py"
done
for m in StrangeBatch{0..6} StrangeThree SevenFlagData SevenFlagAudit SevenHints SevenThird \
         SevenSecond SevenComplete SevenSectionAll SevenMoment{0..3} SevenMomentAll; do
  cmp "lean/$m.lean" "$here/lean/$m.lean"
  echo "byte-identical $m"
done
