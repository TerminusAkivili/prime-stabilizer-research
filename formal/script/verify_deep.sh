#!/usr/bin/env bash
# Extended verification. Both arms start with an empty build directory.
# Auxiliary generators, source CSV files and compiled project modules are unnecessary.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo 'Usage: bash script/verify_deep.sh /path/to/mathlib [all|seven|strange]' >&2
  exit 2
fi
lib="$(cd "$1" && pwd)"
part="${2:-all}"
case "$part" in all|seven|strange) ;; *) echo 'unknown part' >&2; exit 2;; esac
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$(cd "$lib" && lake env printenv LEAN_PATH)"
bin="$(cd "$lib" && lake env which lean)"
"$bin" --version
cd "$here/lean"
check_file () {
  local mod="$1"
  test -s "$mod.lean"
  echo "checking $mod"
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|opaque|native_decide|unsafe|implemented_by|extern|run_tac)([^[:alnum:]_]|$)' "$mod.lean"; then
     echo "Unapproved declaration or shortcut in $mod" >&2
     exit 1
  fi
  "$bin" -j 1 -s 128000 -o "$out/$mod.olean" "$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -Eiq 'sorryAx|failed|error:|warning:|Lean\.ofReduceBool|Lean\.trustCompiler' "$out/$mod.log"; then exit 1; fi
  echo "checked $mod"
}
if [[ "$part" != "seven" ]]; then
  for mod in StrangePlan StrangePhase StrangeComplex StrangeBorn StrangeFourier PureRefinement PauliReplacement PauliFrame PauliQutrit StrangeSmall \
             StrangeBatch{0..6} StrangeThree StrangeNoEquator StrangeOrbits; do
    check_file "$mod"
  done
fi
if [[ "$part" != "strange" ]]; then
  for mod in SevenGame SevenBits SevenFlags SevenFlagData SevenFlagAudit SevenSieve SevenHints \
      SevenPairs SevenCover SevenCores SevenSecond SevenThird SevenComplete \
      SevenSection SevenSectionAll SevenColumns SevenNormalize SevenPacked SevenPairAll \
      SevenMoment SevenMoment{0..3} SevenMomentAll; do
    check_file "$mod"
  done
fi
