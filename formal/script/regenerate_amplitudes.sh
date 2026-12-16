#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/regenerate_amplitudes.sh /path/to/release' >&2; exit 2; fi
dep="$(cd "$1" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp"/{lean,script}
cp "$here"/script/{emitFour,emitSlices}.py "$tmp/script/"
"${PYTHON:-python3}" -B "$tmp/script/emitFour.py" "$dep/code"
"${PYTHON:-python3}" -B "$tmp/script/emitSlices.py" "$dep"
for m in FourCatalog FourPart{0..7} FourMenu SevenSliceAudit; do
  cmp "$tmp/lean/$m.lean" "$here/lean/$m.lean"
  echo "byte-identical $m"
done
