# Extended kernel checks

This page records the original supplementary calculations in v1.0.0. For the subsequent proofs from physical schedules see [Strange states](../checks/strange-lean.md) and [seven qubits](../checks/seven-lean.md). The [current index](../checks/RESULTS.md) and [reproduction guide](../REPRODUCE.md#lean) cover all six papers.

The extended checks are distributed as source. They use the same Lean
4.29.1 and mathlib checkout as the shorter checks in README.md. All
three commands below start in the directory containing this file.

```sh
bash script/verify_lean.sh /path/to/mathlib
bash script/verify_deep.sh /path/to/mathlib strange
bash script/verify_deep.sh /path/to/mathlib seven
```

The last two commands also work as a single command with the argument
`all` in place of the part name. Allow tens of minutes and at least
12 GB of free memory for the large kernel computations. The verifier
does not load project object files from a preceding run. To compare the
20 generated modules byte for byte, run

```sh
PYTHON=python3 bash script/regenerate_deep.sh /path/to/release
```

The generator uses the Python 3.12 standard library and the release's
`data/seven_bounds.csv`. It emits no compiled Lean objects.

The optional command below recompiles all modules and traverses theorem
dependencies in the kernel environment. It rejects project-declared axioms
and dependencies other than propositional extensionality, classical choice
and quotient soundness. Its tally includes generated declaration names.

```sh
python3 script/audit_sources.py /path/to/mathlib lean
```

## Auxiliary and discarded systems

`PureRefinement.refine_pure` proves that every coordinate of a refinement
of a pure marginal is proportional to the same vector.
`PauliReplacement.forced` and `lift` handle forced and logical outcomes.
`replacement` gives the exact overlap after each noncommuting measurement,
for any two vectors in the fixed subspace. The factors in `PauliFrame.coin2`
and `PauliQutrit.coin3` are one half and one third. The two directions of
logical-label transport appear in `PauliReplacement.logical_action` and
`PauliFrame.pullback`. The correcting power is independent of the observed
outcome.

## One to three Strange inputs

`StrangeThree.noTriple` exhausts all 364 first axes, three first
outcomes, 40 second axes and three last outcomes. The 131,040 resulting
records are evaluated from the input amplitudes, without a symmetry
quotient or the Weyl table. The generated blocks partition exactly the
list defined by the pivot convention. `StrangeNoEquator.three_inputs`
interprets the result in complex coordinates with equal moduli in one
of the four Pauli bases and the cube-root exclusion. The same module
contains `one_input` and `two_inputs`.

`StrangeFourier` proves the measurement eigenvalue, Parseval factor and
the pure-clock identity on a three-point orbit. `StrangeOrbits` checks
the three exact normalized spectra, the rays, and separation under all
24 determinant-one matrices on the four lines.

## Seven-copy projections

`SevenCores` enumerates the 3,432 sorted membership patterns. It finds
69 independent triples and two dependent pairs. The two-site singlet
component vanishes for an identical product. `SevenComplete.rank_three`
checks 35,190 signed extensions using section bases. The rank-two search
uses the six-site core. Translate one site to zero, order the other
five, recover the last by xor and use one of five seventh-site columns
up to a change of basis. `SevenSecond.cover` and
`SevenComplete.rank_two` check 9,752 signed extensions in that search.

`SevenSectionAll.every_extension` separately checks that every independent
commuting 14-bit extension reduces to a signed section representative.
It uses exact membership in a binary span, splitting each word into two
seven-bit parts with matching syndromes. `SevenPairAll.every_pair` starts
from two unsorted rows in the column model. It proves the basis change,
translation, sorting and packed-mask inclusion for every independent pair
satisfying the two commuting constraints in that model.

For a rank-one candidate the witness is either a nonidentity logical
Pauli with an inadmissible magnitude or an explicit permutation from
a listed terminal chart. `SevenCover.complete` proves that a passing
group must be represented. `SevenMomentAll.exact_gram` checks the
fast two-column formula against direct computational basis sums on
all 32,768 signed words, then extends equality to arbitrary lists of
those words.

`SevenFlagAudit.upper` obtains the two bounds without the external
decision diagram. Starting with 30 signed group charts, the kernel
checks multiplication, computes both columns' Gram entries and tests
all 240 subspace incidences per chart. It also checks the sum over
the 16 sign choices for each fixed measurement. A proposed potential
depends on a key shared across charts. Collisions are harmless here.
Each inequality for each occurrence is tested against the same
function. Neither optimality nor correctness of a lookup is assumed.

## Classification and reduction to signed cores

The following command checks eight additional algebraic modules and
their prerequisites in a clean directory, including the axiom audit.

```sh
bash script/verify_bridges.sh /path/to/mathlib
```

For arbitrary triples of complex phases, `StrangeCubic.cubic` recovers
the unordered roots, with multiplicities, by inverting the three
Fourier powers. `StrangeLift.ordered` proves uniqueness up to a coordinate
permutation, a clock and a global phase for an ordered spectrum.
`StrangeClassify.classification` treats the three powers in arbitrary
order by adding a quadratic gate and separating the conjugate case.
These results start in a common flat basis.

`SevenGram.rank` proves the rank-one condition from the six zeros, a
nonvanishing leaf, the Gram identities and a common output line at
ratios two and three. `SevenAxis.axis` derives a negative, nonempty
even-weight word from the vanishing of both signed character sums on
an axis. `SevenCoreReduction.reduce` applies this on all three axes
and obtains a simultaneous permutation into the exact lists used in
`SevenCores`. The argument includes parity, intersection sizes and
consistency when the three masks coincide.

## Direct optimization on four inputs and the thirty terminal decoders

```sh
bash script/verify_amplitudes.sh /path/to/mathlib
PYTHON=python3 bash script/regenerate_amplitudes.sh /path/to/release
```

The first command checks the new modules, including axiom dependencies,
in an empty directory. The second compares the eleven generated files
byte for byte. It needs the release's Python code, the two seven-copy
CSV tables and NumPy.

`FourOptimal.fixed_max` and `adaptive_max` prove the greatest values
3/8 and 5/8 on the four-input amplitude model defined by `FourBorn`.
The only input to the finite calculation is a list of second directions.
The code checks 47 second-direction representatives across the four
first weights, all 40 last directions
and 27 ordered outcomes per pair, or 50,760 paths. The tests include all
four output bases. `FourBorn.exact_leaf` identifies the mass of each
accepted branch with its complex Born weight. The maxima and attaining
plans are checked without reading the diagram or a table of probabilities.
`FourOptimal.axes` checks the signatures of all 364 second directions
at each first weight. `FourTypes.local_action` verifies that equal local
tags give a determinant-one change fixing the first direction. The
invariance of the entire continuation under the resulting equivalences
is a separate mathematical step.

`SevenSliceAudit.all_groups` verifies an explicit decoder for each of
the 30 signed charts. The inputs specify pivot sites, free coordinates,
affine permutations and gates. The kernel reconstructs all eight weight
columns of the unnormalized projection at 128 entries, checks the pivot
correction including its phase and evaluates the Hadamard outputs on
the weight-one and weight-two columns. Both are proportional to the
CCZ sign pattern and at least one is nonzero. No amplitude column is
imported from the CSV file.

## Prescribed first measurements with explicit placements

```sh
bash script/verify_first.sh /path/to/mathlib /path/to/release
```

The second argument is optional. With it, the script regenerates the
certificate from `seven_bounds.csv` using the Python standard library
and checks it byte for byte. The kernel computation itself uses no CSV.

`SevenPaths` checks the actual signed sets at each switch between
charts. The seven-site permutation must be bijective, and membership
is checked in both directions after relabelling. This is relevant
because 1,297 entries of the bound table use 1,285 different potential
keys. Six keys are shared by three rank-two entries each. All entries
sharing a key have the same matrix. No identification of physical
groups follows from sharing a key.

`SevenPlaced.all_first` proves the two pointwise maxima for all 119
first-word types in this signed flag model. A successful terminal
must admit the checked CCZ decoder. Each split carries its actual
hyperplane and both signed children, with an explicit reindexing to
the incoming group. Fixed schedules use all sixteen sign choices
on one chart. The argument allows aborts and mixtures. The three
class sizes in `SevenFirst.counts` are 7, 72 and 40.
`SevenOptimum.rates` and `sharp` give the two global optima and the
criterion for attaining the adaptive optimum on a nonstabilizer input.
They do not import the separate reduced decision diagram.

## Universal outputs and single-step Wigner reduction

```sh
bash script/verify_reductions.sh /path/to/mathlib
```

`SevenNecessary.projection_to_core` starts with a universal decoded
leaf, a nonvanishing witness, a signed group and its Gram identities.
It assumes that the decoded map takes the six stabilizer inputs to
zero or Pauli eigenvectors and preserves the norm of their projections,
with the factor of sixteen accounted for. `SevenInterpolation` uses
eight explicit ratios to extend the CCZ identities to all homogeneous
inputs. `SevenUniversal` checks the 63 nontrivial Pauli labels, forcing
six zeros. `SevenTensor` and `SevenProjection` evaluate the character
sums on the actual tensor coordinates. The conclusion includes the
rank-one test, factorization and a permutation into a listed core.

`StrangeWigner.one_update` derives the outcome restriction and the
sum over the discarded coordinate from three-point orthogonality.
`StrangeSymbols` checks the input Wigner symbol and the quadratic
line tests. `StrangeTripleLocal.classify` classifies the 729 pairs of
three-entry columns into 40 tags under the local determinant-one
action. `StrangeCofactor` proves the oriented cross-product identity.
`StrangeRows` counts the 11,232 invertible row changes, including
5,616 of each nonzero determinant.

## Boundaries

The operational reduction from arbitrary ancillary stabilizer circuits
to these descriptions is a separate mathematical argument. In the
seven-copy search, the hypotheses about the decoded map and Gram
identities, as well as transport of physical projections through every
change of coordinates, still require mathematical arguments.
The 44,942 tests above describe the reduced search. The separate C++
and Python calculations use 730,830 trials before that additional
reduction. The full Weyl table and the five- and six-input orbit transport
remain external to the kernel. These files do not claim a full formalization
of all six manuscripts.
