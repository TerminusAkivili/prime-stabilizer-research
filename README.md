# Stabilizer rank and exact magic-state conversion

[中文导读](README.zh-CN.md) · [25 results with page and line references](checks/RESULTS.md) · [Proof audit](REVIEW.md) · [Reproduction](REPRODUCE.md) · [Data](DATA.md) · [Lean types](checks/statements.txt) · [Module checks](checks/lean.csv)

**17 December 2026 · [v1.2.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.2.0) · Exact conversion of Strange states**

With four copies of the Strange state, a fixed measurement schedule prepares a reflection state with probability at most **3/8**. Using the first outcome to choose the next measurements raises the optimum to **5/8**. A fifth input leaves both maxima unchanged. At six inputs one can prepare a specified phase of infinite order with probability **7/96** or, with feedback, **21/32**. These are single-batch results. They use no planar tensor hypothesis.

* [Read the revised paper](papers/03-strange.pdf) or follow the [Lean proof](checks/strange-lean.md) from circuits to the optimality table. The model includes arbitrary finite qutrit stabilizer ancillas, discards with pure accepted outputs and record-dependent final Clifford corrections. The two conjugate phase targets are distinct. Accepting either of them changes the fixed maximum to **7/48**.
* [Download the three-paper archive](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.2.0/stabilizer-proofs-v1.2.0.zip) for all three PDFs and sources, the 520 proof modules they import, exact measurement records and rebuild instructions. The first two PDFs are identical to [v1.1.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.1.0).
* The indices for [odd primes](checks/prime-lean.md), [finite abelian systems](checks/composite-lean.md) and [Strange states](checks/strange-lean.md) cover 16, 7 and 2 numbered results in their respective models. The odd-prime product bound retains spectral and wire correlation hypotheses. The stronger cubic exponents use a Gaussian cut rule. The composite rank applications use prime estimates, including an explicit binary premise for even exponent bounds. Exact extraction, one-copy reduction and uniform conversion do not use these premises.

The complete tag contains all six manuscripts. Papers 4–6 retain the partial proof coverage of [v1.0.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.0.0). No manuscript has received independent human verification or peer review.

## What is being asked?

A cubic phase on three qutrits can be written as three orthogonal stabilizer terms by fixing the last coordinate. For many copies, truncating this expansion is a poor way to study lower bounds. A competing expansion may entangle all copies, and large coefficients may cancel. The first paper compares two placements of a tensor built from the **whole** expansion. It uses a correlation inequality from *Arithmetic tensor geometry* to control cancellation. The second paper changes the local dimension using Pauli measurements.

There is also a different question. How often can measurements on a few copies of a magic state prepare a specified target exactly? In the four-qutrit example, a fixed choice accepts six of sixteen units of probability. Changing the remaining measurements after the first result accepts four more. The other papers study this effect, universal conversion from seven qubits and the arithmetic of returning a borrowed state. These arguments do not require the planar tensor hypotheses.

## The six manuscripts

| PDF and source | Proposed result | Where to check it |
| --- | --- | --- |
| [1. Odd primes](papers/01-odd-prime.pdf) · [TeX](manuscripts/prime) | Conditional product fidelity bound. Universal exact extraction of a cubic state from 2p²(p−2) copies without a planar hypothesis. | [Audit 1](REVIEW.md#odd), [16 results](checks/prime-lean.md), [entry point](code/PaperPrime.lean) |
| [2. Composite dimension](papers/02-composite.pdf) · [TeX](manuscripts/composite) | Prime-dimensional projection of one nonstabilizer and a uniform conversion rate for bounded exponent. Rank applications are conditional. | [Audit 2](REVIEW.md#composite), [7 results](checks/composite-lean.md), [entry point](code/PaperComposite.lean) |
| [3. Strange states](papers/03-strange.pdf) · [TeX](manuscripts/strange) | All equatorial orbits and sharp fixed and adaptive probabilities through six copies. The model permits a Clifford correction at the end. | [Audit 3](REVIEW.md#strange), [proof index](checks/strange-lean.md), [entry point](code/PaperStrange.lean) |
| [4. Seven-copy CCZ](papers/04-seven-ccz.pdf) · [TeX](manuscripts/seven) | Pointwise universal probabilities m₃/3 and m₃/2. The paper also classifies the 119 types of first informative measurement. | [Audit 4](REVIEW.md#seven), [construction](formal/lean/SevenCircuit.lean), [signed flags](formal/lean/SevenOptimum.lean) |
| [5. Heralded conversion](papers/05-field.pdf) · [TeX](manuscripts/field) | The field test changes when a catalyst must also be returned on failure. The fixed-catalyst criterion is normality on its smallest rational subspace. | [Audit 5](REVIEW.md#field), [matrix criterion](code/ReturnCriterion.lean), [ring padding](code/RingPadding.lean) |
| [6. Deterministic synthesis](papers/06-deterministic.pdf) · [TeX](manuscripts/deterministic) | Arithmetic tests for the trace-one state projector and normalized Choi projector with a selectable finite catalyst. | [Audit 6](REVIEW.md#deterministic), [isometry](code/OrderIsometry.lean), [channel](code/ChannelLift.lean) |

## Quick verification

With Lean 4.29.1 and the [pinned mathlib](REPRODUCE.md#lean) built, run the following in the three-paper archive or the complete tag.

```sh
shasum -a 256 -c MANIFEST.sha256
python3 -B formal/script/check_strange_tables.py
python3 -B code/replay.py
python3 -B code/phase_replay.py
PROOF_ROOTS="PaperPrime PaperComposite PaperStrange" PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py /path/to/mathlib code formal/lean
```

The first three papers import [154, 282 and 456 modules](checks/paper-modules.csv). Their union has 520 modules. A clean build checked 7,984 theorem declarations including generated ones and compared the [printed types](checks/statements.txt) with the [query](checks/PaperStatements.lean). The audit traverses axiom dependencies. Mathematical assumptions in a theorem type still matter.

The three Python checks before the Lean command use only the standard library. They compare the published tables with the 15 first-measurement rows and replay 2,403 records in 13 protocols from amplitudes. For all calculations in the full tag, install [requirements.txt](requirements.txt) under Python 3.12 and run `python3 -B verify.py` with a C++17 compiler. All 17 programs passed, with the 26 data tables unchanged. See [REPRODUCE.md](REPRODUCE.md) for the optional generators and TeX builds.

## Contributions and provenance

**zhong, xun zhe** chose the topic and guided the research direction. **OpenAI Codex** conducted the literature and repository searches, proposed the mathematical constructions and proofs, wrote the manuscripts and software, and ran the computations and proof checks. Separate implementations and review passes were AI-assisted and can share errors. No institutional affiliation, endorsement, priority or peer review is claimed.

The layout files adapt parts of the [openai/math LaTeX source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each manuscript directory includes the Apache 2.0 license for that material and identifies the changes. This notice concerns the adapted layout. No additional license for the rest of the collection is granted here.
