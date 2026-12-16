#!/usr/bin/env bash
# Run from any directory. Argument one is an existing mathlib checkout with cache.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/verify_lean.sh /path/to/mathlib' >&2; exit 2; fi
lib="$(cd "$1" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$(cd "$lib" && lake env printenv LEAN_PATH)"
bin="$(cd "$lib" && lake env which lean)"
"$bin" --version
cd "$here/lean"
for mod in SevenGame SevenTable StrangePlan StrangeWitness4 StrangeWitness5 StrangeWitness6 StrangeGame StrangeNodes StrangeTable TiltRepair SevenLinear SevenBits SevenCircuit SevenDecode StrangePhase StrangeComplex StrangeBorn StrangeMatch StrangeSmall; do
  test -s "$mod.lean"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|opaque|native_decide|unsafe|implemented_by|extern|run_tac)([^[:alnum:]_]|$)' "$mod.lean"; then
     echo "Unapproved declaration or shortcut in $mod" >&2
     exit 1
  fi
  "$bin" -j 1 -s 128000 -o "$out/$mod.olean" "$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -Eiq 'sorryAx|failed|error:|warning:|Lean\.ofReduceBool|Lean\.trustCompiler' "$out/$mod.log"; then exit 1; fi
  echo "checked $mod"
done
