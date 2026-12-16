#!/usr/bin/env bash
# Rebuild the generated Lean modules in an isolated directory and compare bytes.
# Argument one must contain code/ and data/ from the matching research release.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 ]]; then echo 'Usage: bash script/regenerate.sh /path/to/deposit' >&2; exit 2; fi
dep="$(cd "$1" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{data,script,lean,frozen}
ln -s "$dep" "$out/frozen/deposit"
cp "$here"/script/{buildSeven,buildStrange,emitSeven,emitStrange,emitStrangeTable}.py "$out/script/"
cp "$here"/script/branches.cpp "$out/script/"
cd "$out"
export PYTHONDONTWRITEBYTECODE=1
python="${PYTHON:-python3}"
"$python" script/buildSeven.py
"$python" script/emitSeven.py
"$python" script/emitStrange.py
awk -F, 'NR>1{if ($3=="empty") $3="";gsub(/\|/," ",$3);print $1,$2,$3}' "$dep/data/weyl.csv" > data/prefix.txt
awk '/^int main\(/{exit} {print}' "$dep/code/character.cpp" > script/character.inc
c++ -O3 -std=c++17 -I "$dep/code" script/branches.cpp -o branches
./branches < data/prefix.txt >data/diagram.raw
"$python" script/buildStrange.py
"$python" script/emitStrangeTable.py
for m in SevenTable StrangeWitness4 StrangeWitness5 StrangeWitness6 StrangeNodes StrangeTable; do
  cmp "lean/$m.lean" "$here/lean/$m.lean"
  echo "byte-identical $m"
done
