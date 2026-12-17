# Stabilizer rank and exact magic-state conversion

[中文导读](README.zh-CN.md) · [Proof audit](REVIEW.md) · [Reproduction](REPRODUCE.md) · [Data](DATA.md) · [Lean types](checks/statements.txt) · [Module checks](checks/lean.csv)

**17 December 2026 · [v1.1.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.1.0) · Odd primes and finite abelian systems**

This release revises the first two papers. The [odd-prime index](checks/prime-lean.md) and the [finite abelian index](checks/composite-lean.md) cover all 16 and 7 numbered results in the stated models. The proofs of the rank bounds retain explicit external hypotheses. The other four manuscripts remain at [v1.0.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.0.0) with partial formal results. None of the papers has been independently verified by a human or peer reviewed.

* [Paper 1](papers/01-odd-prime.pdf) proves the product fidelity bound from the spectral and wire correlation hypotheses. The stronger cubic exponents use a Gaussian cut rule. The exact extraction instrument needs no geometry.
* [Paper 2](papers/02-composite.pdf) proves one-copy reduction and uniform conversion for finite abelian systems without any rank hypothesis. Each product rank theorem uses the corresponding prime estimate. When the exponent bound is even the binary case remains an explicit Lean premise.
* [Download the two-paper archive](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.1.0/stabilizer-rank-v1.1.0.zip) for the two PDFs, TeX, 282 imported proof modules, printed statements and reconstruction commands. The complete tag retains all six manuscripts and the computational data.

## What is being asked?

A cubic phase on three qutrits can be written as three orthogonal stabilizer terms by fixing the last coordinate. For many copies, truncating this expansion is a poor way to study lower bounds. A competing expansion may entangle all copies, and large coefficients may cancel. The first paper compares two placements of a tensor built from the **whole** expansion. It uses a correlation inequality from *Arithmetic tensor geometry* to control cancellation. The second paper changes the local dimension using Pauli measurements.

There is also a different question. How often can measurements on a few copies of a magic state prepare a specified target exactly? In the four-qutrit example, a fixed choice accepts six of sixteen units of probability. Changing the remaining measurements after the first result accepts four more. The other papers study this effect, universal conversion from seven qubits and the arithmetic of returning a borrowed state. These arguments do not require the planar tensor hypotheses.

## The six manuscripts

| PDF and source | Proposed result | Where to check it |
| --- | --- | --- |
| [1. Odd primes](papers/01-odd-prime.pdf) · [TeX](manuscripts/prime) | Conditional product fidelity bound. Universal exact extraction of a cubic state from 2p²(p−2) copies without a planar hypothesis. | [Audit 1](REVIEW.md#odd), [16 results](checks/prime-lean.md), [entry point](code/PaperPrime.lean) |
| [2. Composite dimension](papers/02-composite.pdf) · [TeX](manuscripts/composite) | Prime-dimensional projection of one nonstabilizer and a uniform conversion rate for bounded exponent. Rank applications are conditional. | [Audit 2](REVIEW.md#composite), [7 results](checks/composite-lean.md), [entry point](code/PaperComposite.lean) |
| [3. Strange states](papers/03-strange.pdf) · [TeX](manuscripts/strange) | Exact equatorial conversion through six inputs. Four and five inputs give 3/8 for fixed measurements and 5/8 with feedback. | [Audit 3](REVIEW.md#strange), [four inputs](formal/lean/FourOptimal.lean), [witnesses](formal/lean/StrangeMatch.lean) |
| [4. Seven-copy CCZ](papers/04-seven-ccz.pdf) · [TeX](manuscripts/seven) | Pointwise universal probabilities m₃/3 and m₃/2. The paper also classifies the 119 types of first informative measurement. | [Audit 4](REVIEW.md#seven), [construction](formal/lean/SevenCircuit.lean), [signed flags](formal/lean/SevenOptimum.lean) |
| [5. Heralded conversion](papers/05-field.pdf) · [TeX](manuscripts/field) | The field test changes when a catalyst must also be returned on failure. The fixed-catalyst criterion is normality on its smallest rational subspace. | [Audit 5](REVIEW.md#field), [matrix criterion](code/ReturnCriterion.lean), [ring padding](code/RingPadding.lean) |
| [6. Deterministic synthesis](papers/06-deterministic.pdf) · [TeX](manuscripts/deterministic) | Arithmetic tests for the trace-one state projector and normalized Choi projector with a selectable finite catalyst. | [Audit 6](REVIEW.md#deterministic), [isometry](code/OrderIsometry.lean), [channel](code/ChannelLift.lean) |

## Quick verification

With Lean 4.29.1 and the [specified mathlib revision](REPRODUCE.md#lean) built, run the following in the two-paper archive or the complete tag.

```sh
shasum -a 256 -c MANIFEST.sha256
PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py /path/to/mathlib code
```

The archive contains the [282 imported modules](checks/paper-modules.csv), of which 154 suffice for the first paper. Its clean build checked 3,426 theorem declarations, including generated ones. The same command on the complete tag includes all 309 modules in `code`. The separate [legacy proofs](formal/README.md) in `formal/lean` are outside the two entry points. Read the [Lean output](checks/statements.txt) beside the two statement indices. An axiom audit does not discharge hypotheses in a theorem type.

For the computational checks in the full repository, install [requirements.txt](requirements.txt) under Python 3.12 and run `python3 -B verify.py` with a C++17 compiler available. All 17 programs passed, with all 26 data tables unchanged. See [REPRODUCE.md](REPRODUCE.md) for the remaining checks and TeX builds.

## Contributions and provenance

**zhong, xun zhe** chose the topic and guided the research direction. **OpenAI Codex** conducted the literature and repository searches, proposed the mathematical constructions and proofs, wrote the manuscripts and software, and ran the computations and proof checks. Separate implementations and review passes were AI-assisted and can share errors. No institutional affiliation, endorsement, priority or peer review is claimed.

The layout files adapt parts of the [openai/math LaTeX source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each manuscript directory includes the Apache 2.0 license for that material and identifies the changes. This notice concerns the adapted layout. No additional license for the rest of the collection is granted here.
