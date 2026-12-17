# Reproducing version 1.2.0

The [three-paper ZIP](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.2.0/stabilizer-proofs-v1.2.0.zip) contains the revised papers, their imported proofs, readout records and checks. Its README gives the short rebuild. This document covers the [complete tag](https://github.com/TerminusAkivili/prime-stabilizer-research/tree/v1.2.0), with six manuscripts and all computational data.

## Files and software

Run `shasum -a 256 -c MANIFEST.sha256` on macOS or `sha256sum -c MANIFEST.sha256` on Linux, inside either extracted tree. Each has its own manifest omitting itself. The attachment `SHA256SUMS` covers the focused ZIP and the three PDF downloads. Put the four downloads in one directory before checking that file.

The reference run used macOS on arm64, CPython 3.12.16, NumPy 2.5.5, igraph 1.0.0 for the optional ternary generator, python-flint 0.9.0, Apple Clang 21.0.0 with C++17, Tectonic 0.17.0 and Lean 4.29.1. Keep Python assertions enabled. A POSIX shell, Bash, awk, cmp and a compiler named `c++` are used by the scripts. The pinned mathematical libraries and TeX packages are dependencies. They are not bundled.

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
python -B formal/script/check_strange_tables.py
python -B code/replay.py
python -B code/phase_replay.py
python -B code/weyl_check.py
python -B code/seven_check.py
python -B code/seven_independent.py
python -B code/seven_structure.py
python -B code/catalyst.py
```

The separate [paper-to-table check](formal/script/check_strange_tables.py) compares all five tables in Paper 3 with the integer first-measurement data and the 13 policies grouped by target and schedule. The two replay scripts check the corresponding amplitudes. These three scripts run with Python 3.12 and its standard library in either archive. The paper-to-table check is additional to the 17 programs in `verify.py`.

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

If the dependency cache is unavailable, run `lake build Mathlib` in the checkout. The audit uses its executable and dependency path. It compiles every selected project source in an empty temporary directory and traverses the transitive dependencies of every theorem declaration. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

```sh
PROOF_ROOTS="PaperPrime PaperComposite PaperStrange" PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
```

The three roots import 154, 282 and 456 modules respectively. The [statement index](checks/RESULTS.md) links each numbered result to the TeX source and query. The [combined selection](checks/paper-modules.csv) records membership and SHA-256 sums. It has 520 distinct modules, 375 in `code` and 145 in `formal/lean`. The same command works in both archives. The [query](checks/PaperStatements.lean) has no theorem declarations. Its 79 `#check` and eight `#print` commands reproduce [the recorded output](checks/statements.txt). See the [odd-prime](checks/prime-lean.md), [finite abelian](checks/composite-lean.md) and [Strange](checks/strange-lean.md) indices to interpret the types.

The clean joint build checked 7,984 theorem declarations, including generated ones, in the batch labelled `trio`. The 111 other modules in this tag and all their project dependencies have the same bytes as in v1.1.0. Their earlier checks are recorded in [lean.csv](checks/lean.csv) and [batches.csv](checks/batches.csv). Batches overlap. The theorem declaration counts do not measure the number of mathematical results. To import all 631 modules in one fresh audit, omit `PROOF_ROOTS` as below. This longer run includes the supplementary computations from v1.0.0.

```sh
PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
```

To build just one paper, use any one of `PaperPrime`, `PaperComposite` or `PaperStrange` in a fresh shell without `PROOF_STATEMENTS`. The joint type query imports all three papers.

```sh
PROOF_ROOTS=PaperStrange PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
```

The initial [64 selected declarations](checks/CLAIMS.md) remain available as a historical index of intermediate results. The [calculation list](checks/calculations.csv) and [regeneration record](checks/generated.csv) give individual source hashes.

For shorter runs see [the initial computations](formal/README.md), [amplitude checks](formal/EXTENSION.md), [extended checks](formal/DEEP.md) and [the decoder argument](formal/LINK.md). To check one part, use the relevant line. The first three lines below cover substantial computations.

```sh
bash formal/script/verify_deep.sh "$MATHLIB" strange
bash formal/script/verify_deep.sh "$MATHLIB" seven
bash formal/script/verify_lean.sh "$MATHLIB"
bash formal/script/verify_bridges.sh "$MATHLIB"
bash formal/script/verify_amplitudes.sh "$MATHLIB"
bash formal/script/verify_reductions.sh "$MATHLIB"
bash formal/script/verify_link.sh "$MATHLIB"
```

### Generated Lean files

In a disposable copy, `python3 -B formal/script/lean_rates.py --write` regenerates the fifteen rational witness files used by the first two papers in `code`. Run the manifest check again to compare their bytes. A candidate generator is not a proof of any inequality. Lean checks the inequalities themselves.

The original-input proof of Paper 3 imports 125 generated modules. For a separate byte comparison, use a disposable extracted copy and the versions below. The script writes the source modules in `formal/lean`. It needs neither compiled objects nor the original probability tables. The archive manifest checks every resulting file. The Lean audit checks the certificate predicates and the proofs of soundness.

```sh
python -m pip install numpy==2.5.5 igraph==1.0.0
python -B formal/script/emit_ternary.py
shasum -a 256 -c MANIFEST.sha256
```

The following first three commands compare 6, 20 and 11 generated sources respectively. The last command regenerates one further certificate before checking its 14-module dependency set. These comparisons test consistency with the shipped inputs. Kernel verification concerns the resulting terms and does not assume that the generators are correct.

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

Each output is `manuscripts/<name>/main.pdf`. The page counts are 20, 13, 12, 8, 9 and 7 in that order. The reference build compared extracted text and 144 dpi page pixels after compiling the distributed sources separately. All 69 pages matched. TeX timestamps and PDF IDs can change byte hashes between builds. The release checksums apply to the shipped files.
