# Reading the data

The 26 files under [data](data) are computational outputs and certificates. There are no laboratory observations. The two CSVs under [code](code) are inputs for interpolation. Directions, word labels and syndromes are strings. Preserve leading zeroes and use a CSV reader because several fields contain commas. The [file manifest](MANIFEST.sha256) covers all of these files.

## Prime rates and circuits

`p` denotes an odd prime. The shear and residue tables use natural logarithms for `r_nats` and base two for `lambda_bits`. The last column is p times the rate in bits. The ordered margins check the error, cost and source inequalities. The grids supplement the inequalities in the manuscript. [knots.csv](code/knots.csv) and [switch_knots.csv](code/switch_knots.csv) are rounded starting parameters, with no optimality claim. The residue approximation requires a ≥ 1/35. The exact argument is separate.

| File | Rows | Contents | Producer |
| --- | ---: | --- | --- |
| [rates.csv](data/rates.csv) | 1,228 | Shear witnesses and interval margins | [rates.py](code/rates.py) |
| [switch.csv](data/switch.csv) | 1,228 | Quadratic-residue witnesses and interval margins | [rates.py](code/rates.py) |
| [switch_checks.csv](data/switch_checks.csv) | 10 | Control counts, witnesses and marked data checks | [gates.py](code/gates.py) |
| [switch_moments.csv](data/switch_moments.csv) | 74 | Root-count moment maxima for each tested nonsquare | [gates.py](code/gates.py) |
| [program.csv](data/program.csv) | 384 | Exact qutrit Gram calculation for shift masks and phases | [program.py](code/program.py) |
| [filters.csv](data/filters.csv) | 28 | Finite support and phase families used to test the filtering argument | [filters.py](code/filters.py) |

## Composite systems

The input names refer to deterministic amplitude recipes in [pauli.py](code/pauli.py). The reported quantities are rounded to eleven decimal places. The implementation uses complex double precision and a tolerance of 3 × 10⁻⁹. These are numerical tests of small instances.

| File | Rows | Contents | Producer |
| --- | ---: | --- | --- |
| [pauli_moments.csv](data/pauli_moments.csv) | 60 | Single-measurement moments on finite abelian products | [pauli.py](code/pauli.py) |
| [pauli_stopping.csv](data/pauli_stopping.csv) | 15 | Stopping-tree diagnostics, including mass, depth and threshold | [pauli.py](code/pauli.py) |

## Qutrit Strange inputs

[Paper 3](papers/03-strange.pdf) uses two enumerations. The CSV files below belong to the calculation with representatives in decoded coordinates. The [Lean proof](checks/strange-lean.md) checks a separate enumeration of signed subspaces in the original input coordinates. Its 1,107 nodes for six inputs count all ranks, including 47 rank-two nodes. The 256 ordered second prefixes of the first search and the 4,301 nodes of the historical decision graph count different objects. The [table check](formal/script/check_strange_tables.py) compares final scores, first outcomes and explicit records across the distributed files.

Unnormalized integer masses are divided by the denominator on the same row. A mass of zero can be recorded explicitly. A syndrome beginning with `s` lists ordered trits. An output in Eisenstein coordinates uses pairs a,b for a + bω. The fields `accepted`, `correction` and `output_ray` let the replay code check the final output. For a fixed plan the directions cannot change between syndromes. Adaptive plans may use only outcomes already obtained. Table entries for different target objectives should never be summed as if they arose from the same policy.

| File | Rows | Contents | Producer |
| --- | ---: | --- | --- |
| [amplitudes.csv](data/amplitudes.csv) | 9 | Small-input weights and continuations | [certificates.py](code/certificates.py) |
| [protocols.csv](data/protocols.csv) | 945 | Resolved fixed and feedback witness paths for four to six inputs | [certificates.py](code/certificates.py) |
| [histograms.csv](data/histograms.csv) | 67 | Record multiplicities organized by first result and score | [certificates.py](code/certificates.py) |
| [prefix_values.csv](data/prefix_values.csv) | 11 | Optimization grouped by first weight | [certificates.py](code/certificates.py) |
| [pairs.csv](data/pairs.csv) | 3,366 | Second directions, syndromes and continuation scores | [certificates.py](code/certificates.py) |
| [triple_classes.csv](data/triple_classes.csv) | 234 | Three-direction representatives and site patterns | [certificates.py](code/certificates.py) |
| [continuations.csv](data/continuations.csv) | 6,318 | Branchwise continuation mass for each representative | [certificates.py](code/certificates.py) |
| [orbit_values.csv](data/orbit_values.csv) | 1,785 | Scores by input count and accepted target orbit | [phase_orbits.py](code/phase_orbits.py) |
| [phase_bounds.csv](data/phase_bounds.csv) | 30 | Phase-target upper bounds at the first choice | [phase_orbits.py](code/phase_orbits.py) |
| [phase_protocols.csv](data/phase_protocols.csv) | 1,458 | Oriented and unoriented phase witnesses with corrections | [phase_orbits.py](code/phase_orbits.py) |
| [weyl.csv](data/weyl.csv) | 357 | Separate Weyl coefficient calculation for each retained prefix | [weyl_check.py](code/weyl_check.py) |

## Seven-copy CCZ

The packed integer u + 128v + 16384e encodes the shift mask u, clock mask v and sign bit e, with the first qubit in the low bit. A group is stored in sorted order, including the identity. The columns a,d,re,im represent the Hermitian matrix with diagonal (a,d) and upper-right entry re + i im. The fixed and adaptive scores in `seven_first.csv` are scaled integers. Multiply by |ab(a⁴−b⁴)|²/16, where a and b here denote the two input amplitudes. There are 1,297 signed rows and 1,285 keys in the compressed potential. See [the audit](REVIEW.md#seven).

| File | Rows | Contents | Producer |
| --- | ---: | --- | --- |
| [seven_protocol.csv](data/seven_protocol.csv) | 4 | Four accepted records with pivots and amplitude slices | [seven_check.py](code/seven_check.py) |
| [seven_bounds.csv](data/seven_bounds.csv) | 1,297 | Matrix bounds on signed classes, including the root | [seven_check.py](code/seven_check.py) |
| [seven_decoders.csv](data/seven_decoders.csv) | 30 | Explicit terminal decoders and their supports | [seven_structure.py](code/seven_structure.py) |
| [seven_first.csv](data/seven_first.csv) | 119 | Both signed children and the optima for each first type | [seven_structure.py](code/seven_structure.py) |

## Catalysts

These examples use exact rational or quadratic arithmetic. In `squarefree.csv`, a,b,c,e represent d as a sum of squares. The success fraction refers to the heralded construction. The deterministic column is a separate feasibility indicator.

| File | Rows | Contents | Producer |
| --- | ---: | --- | --- |
| [catalyst_circuit.csv](data/catalyst_circuit.csv) | 20 | Elementary operations in the worked catalyst example | [catalyst.py](code/catalyst.py) |
| [isometry.csv](data/isometry.csv) | 24 | Rows of the five-column correction with a common denominator per row | [catalyst.py](code/catalyst.py) |
| [squarefree.csv](data/squarefree.csv) | 2,490 | Small squarefree targets and catalyst sizes | [catalyst.py](code/catalyst.py) |

There are 21,591 data rows in total, excluding the column headers. The [reproduction guide](REPRODUCE.md) gives the command for the complete check.
