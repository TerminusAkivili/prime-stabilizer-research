# Exact checks for the decision problems and the tilt inequality

This page records the original supplementary calculations in v1.0.0. For the subsequent proofs from physical schedules see [Strange states](../checks/strange-lean.md) and [seven qubits](../checks/seven-lean.md). The [current index](../checks/RESULTS.md) and [reproduction guide](../REPRODUCE.md#lean) cover all six papers.

Use Lean 4.29.1, with `lean` and `lake` on PATH, and a built mathlib checkout
at commit `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Only the named imports
are needed. From this directory run

```sh
bash script/verify_lean.sh /path/to/mathlib
```

The checker writes compiled files to an empty temporary directory. No imported
project binaries, external oracle, or native decision procedure are needed.
The large computations are checked by kernel reduction. Allow several GB of RAM.
To regenerate the six table and witness modules, use Python 3.12 with NumPy
and a C++17 compiler. The argument contains `code/` and `data/` from this release.

```sh
PYTHON=python3 bash script/regenerate.sh /path/to/release
```

The second command compares freshly emitted sources byte for byte. The Lean
checks stand on their own. Regeneration tests the connection to the files in
this release, without proving correctness of the generators.

## Scope

* `SevenGame` proves a sharp strategy bound for binary measurement trees with
  convex mixing and abandonment. It compares integer Hermitian forms on
  arbitrary normalized complex pairs. `SevenTable.seven_optima` gives the
  fixed and adaptive maxima on the supplied reduced graph. The module also
  treats the 119 first-axis types. The generator reconstructs child
  incidences by signed hyperplanes in the supplied orbit table.
* `StrangePlan` implements exact unnormalized amplitudes over the Eisenstein
  integers. `StrangeWitness4`, `StrangeWitness5` and `StrangeWitness6`
  check 13 explicit policies from their directions and terminal corrections.
  They recompute scores from product inputs. A claim of fixed scheduling
  also checks agreement of the directions across outcomes.
* `StrangeGame` and `StrangeTable` prove greatest attainable scores for
  the given reduced games, including adaptive and fixed choices in their
  respective order. The files retain choices before optimization. Generation
  uses the Weyl routines and the three-plane transport from the release.
* `TiltRepair.threshold` gives the exact threshold for the three scalar
  sign tests in the prime-rate argument. `old_step_fails` records a
  rational counterexample to extending these tests to every positive tilt.

The physical normal form, completeness of the orbit tables, and correspondence
of terminal tests to physical target conversion require separate arguments.
The Lean theorems above do not certify the six manuscripts end to end.
The two decision diagrams and the separate replay implementation are finite
mathematical models. Their interface with the operational statements is part
of the manuscript audit.
