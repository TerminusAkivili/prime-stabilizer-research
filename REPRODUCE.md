# Reproducing version 1.0.0

The checks below are independent entry points. They run locally after dependency installation. All project inputs are in the repository. The public GitHub release includes a ZIP containing this tree without Git metadata.

## Files and software

Run the commands from the root of the extracted distribution. On macOS, use `shasum -a 256 -c MANIFEST.sha256`. On Linux, `sha256sum -c MANIFEST.sha256` checks the same list. The manifest omits itself. The file `SHA256SUMS` attached to the release covers the distribution ZIP and the six individual PDF downloads. Download those files to one directory before checking the attachment list.

The reference run used macOS on arm64, CPython 3.12.16, NumPy 2.5.5, python-flint 0.9.0, Apple Clang 21.0.0 with C++17, Tectonic 0.17.0 and Lean 4.29.1. Keep Python assertions enabled. A POSIX shell, Bash, awk, cmp and a compiler named `c++` are used by the scripts. The pinned mathematical libraries and TeX packages are dependencies. They are not bundled.

## Calculations

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py
```

The last line of a successful run reads `17 programs passed. 26 CSV files unchanged.` This checks all the files in [data](data). The two small CSVs in [code](code) are interpolation inputs. For the prime tables, decimal interval arithmetic and Arb independently check the proposed parameters. The extra [Arb pass](formal/script/rate_margins.py) checks the literal witnesses and both 1,228-row grids at 256 bits. The checks prove inequalities for supplied witnesses. They do not optimize over all parameters or replace the analytic range argument.

For a narrower check run one or more commands from this group. The C++ sources are compiled in temporary directories by Python. No manual binary installation is needed.

```sh
python -B code/rates.py
python -B code/arb_check.py
python -B formal/script/rate_margins.py "$PWD"
python -B code/pauli.py
python -B code/replay.py
python -B code/phase_replay.py
python -B code/weyl_check.py
python -B code/seven_check.py
python -B code/seven_independent.py
python -B code/seven_structure.py
python -B code/catalyst.py
```

Table producers compare against the released data by default. Several support `--write` for regeneration. Use that option only on a disposable copy. The two Pauli stress-test tables contain rounded floating-point diagnostics. Differences in FFT libraries can change rounding. Check the tolerance in [pauli.py](code/pauli.py) before interpreting a difference. The other tables and the exact kernel checks are described in [DATA.md](DATA.md) and [REVIEW.md](REVIEW.md).

<a id="lean"></a>
## Lean

Use a checkout of [mathlib at 5e932f97](https://github.com/leanprover-community/mathlib4/tree/5e932f97dd25535344f80f9dd8da3aab83df0fe6), built using Lean 4.29.1. The commands below assume git and elan with `lake` available. Set `MATHLIB` to a fresh directory outside the distribution, or skip the setup block for an already built checkout at that revision.

```sh
export MATHLIB="$PWD/../mathlib4-for-stabilizer"
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
(
  cd "$MATHLIB" || exit 1
  git checkout --detach 5e932f97dd25535344f80f9dd8da3aab83df0fe6
  lake env lean --version
  lake exe cache get
)
```

Use `lake build Mathlib` in that checkout if the dependency cache is unavailable. The audit obtains its executable and import paths from this checkout. It does not load precompiled project files. The two project source directories can be checked in one invocation or separately. The following command covers both.

```sh
python -B formal/script/audit_sources.py "$MATHLIB" code formal/lean
```

Allow at least 12 GB of free memory and ample time for the deep kernel reductions. On the reference machine the largest sets of reductions took tens of minutes. The script checks every file in import order, prints SHA-256 hashes and theorem-declaration counts and rejects unexpected transitive axiom dependencies. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. Generated declarations enter the counts. Counts measure the kernel environment and are not counts of published mathematical claims.

Each of the 174 module hashes in the [module index](checks/lean.csv) is matched to at least one of the seven [clean build batches](checks/batches.csv). The batches overlap. A separate joint dependency traversal loaded all 174 modules together. Its 4,224 theorem declarations include compiler-generated results. The joint traversal reused 160 local object files from modules whose source hashes had passed clean batch audits and recompiled 14 modules. No compiled Lean object is distributed. The two checks agree on every module count. The [statement index](checks/CLAIMS.md) links 64 selected declarations to their sources and lists the actual types printed by Lean. The command above rebuilds all sources from scratch. See [the audit](REVIEW.md) for the mathematical statements, [the program runs](checks/calculations.csv) for the calculations and [the regeneration record](checks/generated.csv) for the 38 generated modules.

For shorter runs see [the initial computations](formal/README.md), [amplitude checks](formal/EXTENSION.md), [extended checks](formal/DEEP.md) and [the decoder argument](formal/LINK.md). To check one part, use the relevant line. The first three lines below cover substantial computations.

```sh
python -B formal/script/audit_sources.py "$MATHLIB" code
bash formal/script/verify_deep.sh "$MATHLIB" strange
bash formal/script/verify_deep.sh "$MATHLIB" seven
bash formal/script/verify_lean.sh "$MATHLIB"
bash formal/script/verify_bridges.sh "$MATHLIB"
bash formal/script/verify_amplitudes.sh "$MATHLIB"
bash formal/script/verify_reductions.sh "$MATHLIB"
bash formal/script/verify_link.sh "$MATHLIB"
```

### Generated Lean files

The first three commands compare 6, 20 and 11 generated sources respectively. The last command regenerates one further certificate before checking its 14-module dependency set. These comparisons test consistency with the shipped inputs. Kernel verification concerns the resulting terms and does not assume that the generators are correct.

```sh
export PYTHON="$(command -v python)"
bash formal/script/regenerate.sh "$PWD"
bash formal/script/regenerate_deep.sh "$PWD"
bash formal/script/regenerate_amplitudes.sh "$PWD"
bash formal/script/verify_first.sh "$MATHLIB" "$PWD"
```

## Manuscripts

Each folder contains a complete TeX source with its own preamble and inline bibliography. For example, `cd manuscripts/prime` and run `tectonic main.tex`. An initial run may need to download TeX packages. From the distribution root the following loop rebuilds all six without altering the archived PDFs.

```sh
for name in prime composite strange seven field deterministic
do
  (cd "manuscripts/$name" && tectonic main.tex) || exit 1
done
```

Each output is `manuscripts/<name>/main.pdf`. The page counts are 20, 13, 10, 8, 9 and 7 in that order. The reference build compared extracted text and 112 dpi page pixels after compiling the distributed sources separately. All 67 pages matched. TeX timestamps and PDF IDs can change byte hashes between builds. The release checksums apply to the shipped files.
