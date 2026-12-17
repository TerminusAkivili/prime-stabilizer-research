# Stabilizer rank and exact magic-state conversion

[中文导读](README.zh-CN.md) · [Six-paper ZIP](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.3.0/stabilizer-proofs-v1.3.0.zip) · [41 numbered results](checks/RESULTS.md) · [Proof audit](REVIEW.md) · [Reproduction](REPRODUCE.md) · [Data dictionary](DATA.md)

**[v1.3.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.3.0) · 17 December 2026 (UTC) · Research manuscripts for review**

How many stabilizer terms does it take to approximate a product of pure states? Papers 1 and 2 give lower bounds under explicit geometric hypotheses. Papers 3–6 ask how often a stabilizer circuit can convert a resource into another state and when it can return a borrowed state unchanged. These four papers use no hypothesis from tensor geometry.

This version revises Papers 1, 2 and 4–6. Paper 3 retains the [v1.2.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.2.0) text and PDF. All six are available with TeX, Lean sources, computational records and verification instructions. No paper has received independent human verification or peer review.

## Papers

| PDF and TeX | Main question and result | Lean guide |
| --- | --- | --- |
| [1. Odd prime dimension](papers/01-odd-prime.pdf) · [TeX](manuscripts/prime) | A conditional fidelity bound for products of arbitrary pure blocks. A separate construction extracts a cubic state from 2p²(p−2) identical copies of any pure nonstabilizer with positive probability. | [16 results](checks/prime-lean.md) |
| [2. Finite abelian groups](papers/02-composite.pdf) · [TeX](manuscripts/composite) | One copy suffices for projection to a prime system. A uniform conversion rate at bounded exponent transfers the prime estimates to products. The proof includes the binary case. | [7 results](checks/composite-lean.md) |
| [3. Strange states](papers/03-strange.pdf) · [TeX](manuscripts/strange) | Attainable equatorial orbits and optimal probabilities through six copies. With four or five copies the optimum for reflection rises from 3/8 to 5/8 with feedback. | [2 results](checks/strange-lean.md) |
| [4. Seven-copy CCZ](papers/04-seven-ccz.pdf) · [TeX](manuscripts/seven) | For seven identical unknown qubits, universal protocols attain m₃/3 with fixed measurements and m₃/2 with one round of feedback. The paper classifies 119 first measurements up to site permutations. | [2 results](checks/seven-lean.md) |
| [5. Heralded conversion](papers/05-field.pdf) · [TeX](manuscripts/field) | The field test on amplitude ratios depends on whether a catalyst must return on failure. The paper treats both a chosen catalyst and a specified one. | [7 results](checks/field-lean.md) |
| [6. Deterministic synthesis](papers/06-deterministic.pdf) · [TeX](manuscripts/deterministic) | With a selectable finite pure catalyst, a test on projector entries characterizes deterministic preparation and implementation of isometric channels. It also determines the catalyst size for quadratic qubit targets. | [7 results](checks/deterministic-lean.md) |

For Paper 4, $m_3=(1-x^6-y^6-z^6)/2$ for a pure state with Bloch vector $(x,y,z)$. Both optima are pointwise over protocols that must succeed with positive probability on every pure nonstabilizer. No catalyst is allowed.

## Reading the rank bounds

For a unit vector $\psi_i$, let $d_i$ be one minus its largest squared overlap with a unit stabilizer. Put $D=\sum_i d_i$. Under the assumptions below, every nonzero joint approximant $v$ satisfies

$$
F\left(\bigotimes_i\psi_i,v\right)\leq \chi(v)\exp(-cD).
$$

Here $F$ is squared fidelity and $\chi$ is stabilizer rank. Individual terms in the approximant may entangle all registers. In Paper 2, the same positive $c$ works for all finite abelian registers killed by a fixed integer $d\geq 2$. Repeating a fixed nonstabilizer makes $D$ grow linearly. Treating one large state as a single factor gives $D\leq 1$. The conclusion concerns the stabilizer expansion of a specified product. It does not rule out other classical descriptions.

The [printed hypotheses](checks/geometry/statements.txt) refer to a nonempty family of ordinary planar systems. The fidelity estimate also uses the positive-cosine inequality for wire products. The sharper shear estimates use the Gaussian code formula. Lean derives the rectangular integrals, projection counts and finite comparison from the corresponding assumptions. The external geometric theorems are described in [the audit](REVIEW.md#odd). The [odd-prime extraction and compression circuits](checks/circuits/statements.txt), one-copy projection and uniform conversion require no planar hypotheses.

## Checking the release

The [index](checks/RESULTS.md) links each numbered result to its PDF page, TeX source, queries and printed output. The [six proof selections](checks/paper-modules.csv) share imports and contain 897 distinct modules. The [complete inventory](checks/lean.csv) includes 37 supplementary modules. The [three clean builds](checks/batches.csv) overlap. The kernel checks concern the formal statements with their stated premises.

Run the following from the extracted root. The two Python checks use only the standard library. On Linux use `sha256sum -c MANIFEST.sha256` for the first line.

```sh
shasum -a 256 -c MANIFEST.sha256
python3 -B formal/script/check_release.py
python3 -B formal/script/check_strange_tables.py
```

The [reproduction guide](REPRODUCE.md) gives the commands for Lean 4.29.1 and the pinned mathlib, all 17 computational checks, regeneration of 180 Lean sources and comparison of [75 PDF pages](checks/manuscripts.csv). The [26 data tables](DATA.md) contain calculated values and certificates. No experimental observations are reported.

## Contributions and provenance

**zhong, xun zhe** chose the topic and guided the research direction. **OpenAI Codex** conducted the literature and repository searches, proposed the mathematical constructions and proofs, wrote the manuscripts and software, and ran the computations and proof checks. Separate implementations and review passes were AI-assisted and can share errors. No institutional affiliation, endorsement, priority or peer review is claimed.

The layout files adapt parts of the [openai/math LaTeX source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex). Each manuscript directory includes the Apache 2.0 license for that material and identifies the changes. This notice concerns the adapted layout. No additional license for the rest of the collection is granted here.
