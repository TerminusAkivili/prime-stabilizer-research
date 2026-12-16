# Stabilizer rank and exact magic-state conversion

[中文导读](README.zh-CN.md) · [Proof audit](REVIEW.md) · [Reproduction](REPRODUCE.md) · [Data dictionary](DATA.md) · [Lean statements](checks/CLAIMS.md) · [Module checks](checks/lean.csv)

**Research drafts for review · 17 December 2026 · v1.0.0.** The rank bounds in the first two papers have explicit external hypotheses. No paper has a complete Lean proof of its full operational statement. The repository contains the arguments, the underlying finite calculations and machine-checked parts of the proofs. There has been no independent human verification or peer review.

## What is being asked?

A cubic phase on three qutrits can be written as three orthogonal stabilizer terms by fixing the last coordinate. For many copies, truncating this expansion is a poor way to study lower bounds. A competing expansion may entangle all copies, and large coefficients may cancel. The first paper compares two placements of a tensor built from the **whole** expansion. It uses a correlation inequality from *Arithmetic tensor geometry* to control cancellation. The second paper changes the local dimension using Pauli measurements.

There is also a different question. How often can measurements on a few copies of a magic state prepare a specified target exactly? In the four-qutrit example, a fixed choice accepts six of sixteen units of probability. Changing the remaining measurements after the first result accepts four more. The other papers study this effect, universal conversion from seven qubits and the arithmetic of returning a borrowed state. These arguments do not require the planar tensor hypotheses.

## The six manuscripts

| PDF and source | Proposed result | Where to check it |
| --- | --- | --- |
| [1. Odd primes](papers/01-odd-prime.pdf) · [TeX](manuscripts/prime) | Conditional product fidelity bound. Universal exact extraction of a cubic state from 2p²(p−2) copies without a planar hypothesis. | [Audit 1](REVIEW.md#odd), [extraction](code/ExtractionInstrument.lean), [conditional estimate](code/CubicBound.lean) |
| [2. Composite dimension](papers/02-composite.pdf) · [TeX](manuscripts/composite) | Prime-dimensional projection of one nonstabilizer and a uniform conversion rate for bounded exponent. Rank applications are conditional. | [Audit 2](REVIEW.md#composite), [descent](code/UniformDescent.lean), [transfer](code/CompositeTransfer.lean) |
| [3. Strange states](papers/03-strange.pdf) · [TeX](manuscripts/strange) | Exact equatorial conversion through six inputs. Four and five inputs give 3/8 for fixed measurements and 5/8 with feedback. | [Audit 3](REVIEW.md#strange), [four inputs](formal/lean/FourOptimal.lean), [witnesses](formal/lean/StrangeMatch.lean) |
| [4. Seven-copy CCZ](papers/04-seven-ccz.pdf) · [TeX](manuscripts/seven) | Pointwise universal probabilities m₃/3 and m₃/2. The paper also classifies the 119 types of first informative measurement. | [Audit 4](REVIEW.md#seven), [construction](formal/lean/SevenCircuit.lean), [signed flags](formal/lean/SevenOptimum.lean) |
| [5. Heralded conversion](papers/05-field.pdf) · [TeX](manuscripts/field) | The field test changes when a catalyst must also be returned on failure. The fixed-catalyst criterion is normality on its smallest rational subspace. | [Audit 5](REVIEW.md#field), [matrix criterion](code/ReturnCriterion.lean), [ring padding](code/RingPadding.lean) |
| [6. Deterministic synthesis](papers/06-deterministic.pdf) · [TeX](manuscripts/deterministic) | Arithmetic tests for the trace-one state projector and normalized Choi projector with a selectable finite catalyst. | [Audit 6](REVIEW.md#deterministic), [isometry](code/OrderIsometry.lean), [channel](code/ChannelLift.lean) |

[Open the tagged release](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.0.0) for the six PDFs and an archive of sources, data and checks. The archive includes a [file manifest](MANIFEST.sha256). The [audit](REVIEW.md) distinguishes assumptions in the mathematics from additional hypotheses still needed to connect the Lean proofs.

## Quick verification

With Python 3.12, a C++17 compiler and the packages in [requirements.txt](requirements.txt), run from a clean copy of this directory.

```sh
shasum -a 256 -c MANIFEST.sha256
python3 -B verify.py
```

The second command checks 26 CSV files with 17 programs. The Lean checks are separate. With Lean 4.29.1 and the [specified mathlib revision](REPRODUCE.md#lean) already built, run

```sh
python3 -B formal/script/audit_sources.py /path/to/mathlib code formal/lean
```

The audit compiles project sources in a new temporary directory, then follows the dependencies of every theorem declaration. All 174 source modules passed this check in overlapping clean batches. The [statement index](checks/CLAIMS.md) shows 64 selected Lean types and links each to the relevant line of source. A successful run certifies the statements as written in Lean. Read the hypotheses of each statement before using it.

## Contributions and provenance

**zhong, xun zhe** chose the topic and guided the research direction. **OpenAI Codex** conducted the literature and repository searches, proposed the mathematical constructions and proofs, wrote the manuscripts and software, and ran the computations and proof checks. Separate implementations and review passes were AI-assisted and can share errors. No institutional affiliation, endorsement, priority or peer review is claimed.

The layout files adapt parts of the [openai/math LaTeX source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each manuscript directory includes the Apache 2.0 license for that material and identifies the changes. This notice concerns the adapted layout. No additional license for the rest of the collection is granted here.
