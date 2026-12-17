# Reproducing version 1.3.0

The [six-paper ZIP](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.3.0/stabilizer-proofs-v1.3.0.zip) and [tag](https://github.com/TerminusAkivili/prime-stabilizer-research/tree/v1.3.0) contain the same files. Start in the extracted root. Each file except the manifest itself has an entry in `MANIFEST.sha256`. Use `shasum -a 256 -c MANIFEST.sha256` on macOS or `sha256sum -c MANIFEST.sha256` on Linux. The separate release file `SHA256SUMS` covers the six PDF attachments and the ZIP. Check it in a directory containing all seven downloads.

## Files and software

The reference run used macOS on arm64, CPython 3.12.16, NumPy 2.5.5, igraph 1.0.0 for the optional ternary generator, python-flint 0.9.0, Apple Clang 21.0.0 with C++17, Tectonic 0.17.0 and Lean 4.29.1. Keep Python assertions enabled. A POSIX shell, Bash, awk, cmp and a compiler named `c++` are used by the scripts. The pinned mathematical libraries and TeX packages are dependencies. They are not bundled.

### File consistency

```sh
python3 -B formal/script/check_release.py
python3 -B formal/script/check_strange_tables.py
```

These two scripts use the Python standard library. They compare the six indices, the three query files, the import graph, the recorded source hashes, and examples in Papers 3, 4 and 6. The first script checks the 119 types of first measurement, the integer entries and Gram matrix of the five-column isometry, and 2,490 squarefree examples. The second checks all five Strange tables. The kernel and TeX checks below can be run independently.

## Calculations

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py
```

The last line of a successful run reads `17 programs passed. 26 CSV files unchanged.` This checks all the files in [data](data). The two small CSVs in [code](code) are interpolation inputs. For the prime tables, decimal interval arithmetic and Arb independently check the proposed parameters. The extra [Arb pass](formal/script/rate_margins.py) checks the literal witnesses and both 1,228-row grids at 256 bits. The checks prove inequalities for supplied witnesses. They do not optimize over all parameters or replace the analytic range argument.

For a narrower check run one or more commands from this group. The C++ sources are compiled in temporary directories by Python. A C++17 compiler must be available.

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

The separate [paper-to-table check](formal/script/check_strange_tables.py) compares all five tables in Paper 3 with the integer first-measurement data and the 13 policies grouped by target and schedule. The two replay scripts check the corresponding amplitudes. These three scripts run with Python 3.12 and its standard library in the extracted tree. The paper-to-table check is additional to the 17 programs in `verify.py`.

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

### Complete rebuild

Run the following from the extracted root. The first command selects all 934 proof modules, including the 37 supplementary modules outside the paper indices. The other two commands print the geometric and operational statements in their own clean builds. The checks stop on compiler warnings, rejected source constructs, extra axioms or changed statement output.

```sh
PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
PROOF_ROOTS="ATGPrime ATGComposite" PROOF_STATEMENTS=checks/geometry PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
PROOF_ROOTS="PrimeInstrument PrimeCompression" PROOF_STATEMENTS=checks/circuits PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
```

For less memory use set `PROOF_JOBS=1`. For a single paper select the roots in the second column and leave `PROOF_STATEMENTS` unset. A root includes its transitive imports. For example, `PROOF_ROOTS=PaperSeven PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean` verifies the fourth paper.

| Paper | Roots | Distinct modules |
| --- | --- | ---: |
| [Odd primes](checks/prime-lean.md) | `ATGPrime PrimeInstrument PrimeCompression` | 298 |
| [Finite abelian groups](checks/composite-lean.md) | `ATGComposite` | 355 |
| [Strange states](checks/strange-lean.md) | `PaperStrange` | 456 |
| [Seven qubits](checks/seven-lean.md) | `PaperSeven` | 374 |
| [Heralded conversion](checks/field-lean.md) | `PaperField` | 366 |
| [Deterministic synthesis](checks/deterministic-lean.md) | `PaperDeterministic` | 435 |

The [statement index](checks/RESULTS.md) maps the printed types to their paper, page, TeX and declarations. The six original roots from `PaperPrime` to `PaperDeterministic` have 210 queries in [the main file](checks/PaperStatements.lean). There are 22 more in [the geometric specialization](checks/geometry/PaperStatements.lean) and nine in [the physical constructions](checks/circuits/PaperStatements.lean). A statement may have explicit hypotheses even if the axiom scan finds only standard axioms.

### Reference runs for this release

The [paper import sets](checks/paper-modules.csv) have 897 distinct members. The [entire inventory](checks/lean.csv) records a hash, a declaration count and membership in each [clean batch](checks/batches.csv). The reference runs used three empty build directories. The first covered 893 modules. The 356-module geometric run added 35 distinct sources and the 251-module circuit run added six. Repeated sources had identical hashes and declaration counts. An additional simultaneous import checked that all 934 coexist. Summing the three batch counts would double-count shared modules. The declaration counts include generated declarations.

To reproduce those batches exactly, substitute the following command for the first command under Complete rebuild, then use the two `PROOF_ROOTS` commands there. This uses the recorded source list to select just the first batch. Lean reconstructs every object in that selection.

```sh
six=$(python3 -c 'import csv,pathlib; print(" ".join(pathlib.Path(r["source"]).stem for r in csv.DictReader(open("checks/lean.csv")) if "six" in r["clean_batches"].split()))')
PROOF_ROOTS="$six" PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py "$MATHLIB" code formal/lean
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

In a disposable copy, `python3 -B formal/script/lean_rates.py --write` regenerates the seventeen rational witness files used by the first two papers in `code`. Run the manifest check again to compare their bytes. A candidate generator is not a proof of any inequality. Lean checks the inequalities themselves.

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

Each output is `manuscripts/<name>/main.pdf`. The page counts are 21, 15, 12, 9, 10 and 8. The reference build compared text and 144 dpi page pixels after separately compiling the distributed sources. [All 75 pages matched](checks/manuscripts.csv). TeX timestamps and PDF IDs can change the byte hashes. The release checksums apply to the shipped files.

For a direct comparison, install PyMuPDF in the Python environment and run the following. The script compiles in temporary directories, checks references and bibliography entries, and compares each pair of pages with the same renderer. A different TeX bundle or font set may affect line breaks.

```sh
python -m pip install PyMuPDF
python -B formal/script/check_pdfs.py
```
