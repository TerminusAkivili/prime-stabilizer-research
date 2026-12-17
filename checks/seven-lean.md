# Seven pure qubits in Lean

[Paper](../manuscripts/seven/body.tex) · [Entry point](../code/PaperSeven.lean) · [Audit](../formal/script/parallel_audit.py)

The source is one unknown pure qubit on seven identical wires. The target is CCZ up to a known Clifford correction. There is no catalyst. `Heptad.Herald` tests every normalized nonstabilizer input and allows refined outputs of a pure marginal. The exact target is represented by its ray, with squared norm 8. The input norm and all probabilities use the actual unnormalized branch vectors. The proof assumes neither spectral sufficiency nor completeness of a precomputed list.

| Statement | Lean declarations | What is checked |
| --- | --- | --- |
| Theorem 1.1 | [seven_optimal and witnesses](../code/HepOptimal.lean) | Greatest values in the fixed, adaptive and single-feedback models. One choice of the two circuits realizes the rates at every input. Both succeed with positive probability on every nonstabilizer. |
| Theorem 1.2 | [all_first](../code/HepFirst.lean), [first_general and available_protocols](../code/HepFirstFull.lean), [impossible_branch](../code/HepPrescribed.lean) | Both signs of any nonidentity word, simultaneous attainment on all normalized inputs, impossibility for each missing type. Measuring a subspace on every accepted path suffices for the upper bound, even if it occurs later. [Run.prepend and Run.decompose](../code/AbelReorder.lean) move the prescribed check to the front. |
| Counts and directions | [axis representatives](../code/HepType.lean), [matching by counts](../code/HepCounts.lean), [projectors](../code/HepAxis.lean), [counts](../formal/lean/SevenFirst.lean) | Actual words and signed projections, the 119 types and their 7, 72, 40 partition. |
| Introductory examples | [Spherical.means, diagonal_input](../code/HepAverages.lean) | The two sphere averages follow for every normalized spherical average on continuous functions with rotation-invariant even moments. [The calculation](../code/HepSphere.lean) derives the moments from unit length and equality for directions of equal length. |
| Section 2 | [tests and arm_data](../code/HepArms.lean), [first_pair](../code/HepStages.lean), [four_round, bothA_fixed, all_pay](../code/HepCircuit.lean) | Sign corrections included on both parities. The first two checks form a four-outcome resolution, each with a fixed continuation. Both A arms are syndromes of the same unsigned measurement. [SevenDecode.ccz](../formal/lean/SevenDecode.lean) also checks the explicit pivot and slice formulas. |
| Section 3 | [Herald.line and erases](../code/HepHerald.lean), [Ready.correct](../code/HepDecoder.lean), [Ready.necessary](../code/HepLink.lean), [Ready.pay](../code/HepPay.lean) | Pure-output refinement, polynomial continuation, six zeros, rank, necessary character tests and the actual projection probability. |
| Sections 4 and 5 | [Ready.charted](../code/HepComplete.lean), [charted_iff](../code/HepAttest.lean) | All physical terminal codes pass through the signed-core search. The converse uses actual slice operators and exact decoders for all 30 charts. |
| Adaptive and fixed bounds | [barrier](../code/HepValue.lean), [adaptive_bound and adaptive_limit](../code/HepAdaptive.lean), [fixed_bound](../code/HepStatic.lean) | Binary refinements, repeated ranks, arbitrary finite ancillary registers, selection of successful syndromes, truncation of unbounded finite records. Zero-probability prefixes require no division. |
| Matching strategies | [relay](../code/HepAlign.lean), [run_plan](../code/HepPlan.lean), [fixed_witness](../code/HepBatch.lean) | Both inclusions of the signed groups under each position permutation are checked. A hash or matrix equality alone cannot transfer a continuation. |

The physical model uses [Schedule](../code/AbelSchedule.lean), [Run and Static](../code/AbelTrial.lean) and [Stream](../code/AbelStream.lean). The [generic upper bound](../code/AbelBarrier.lean) works for any allowable ancillary space and any live stabilizer map along the record. [Static.sectors](../code/AbelResolution.lean) enforces a common unsigned measurement. [Decodable.fixed](../code/AbelWinning.lean) constructs one physical decoder schedule. These lemmas also serve the qutrit problem. The search uses kernel checks over a reduced enumeration. Counts of intermediate trials in the two external programs are reproducibility data and are not hypotheses of the Lean proof.

```sh
PROOF_ROOTS=PaperSeven PROOF_JOBS=4 python3 formal/script/parallel_audit.py /path/to/mathlib formal/lean code
```
