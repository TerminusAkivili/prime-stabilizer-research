# Strange states in Lean

[PDF](../papers/03-strange.pdf) · [TeX](../manuscripts/strange/body.tex) · [Printed types](statements.txt) · [Query file](PaperStatements.lean) · [Entry point](../code/PaperStrange.lean) · [Audit](../formal/script/parallel_audit.py)

Each run consumes one batch of n copies of the normalized qutrit (0,1,−1)/√2. The cutoffs in Theorem 1.1 refer to n, with no bound on the number of finite stabilizer ancillas. All ancillary preparations use elementary ternary registers. Complex conjugation is excluded from the allowed corrections. The physical primitives are in `AbelPauli` and the qutrit results in `Ternary`. The statements require no hypothesis on tensor geometry, search coverage, optimal policies or a decoder. These results do not optimize recycling, gate injection or the batch size beyond six.

The two numbered results are Theorem 1.1 and Lemma 5.1. The other entries record parts of those proofs or consequences stated in the text.

| Statement | Declarations | Scope |
| --- | --- | --- |
| Theorem 1.1, probabilities | [strange_optimal](../code/TernaryMain.lean), [coarse_optimal](../code/TernaryDiscard.lean) | Two greatest values for each objective, including any equatorial nonstabilizer outside the three listed orbits. The latter theorem allows a pure marginal after discards and covers the zero-copy case too. |
| Theorem 1.1, list | [exhaustive, reaches_iff](../code/TernaryList.lean), [separate](../code/TernaryIndex.lean) | For 1 ≤ n ≤ 6, every equatorial output of a spectator-preserving linear branch is in the list. Every listed ray is attained with nonzero probability by a physical branch, with a Clifford correction. All three orbits are different. |
| Sections 1 and 5 | [flat_stabilizer](../code/TernaryStabilizer.lean), [flat_iff, magic_iff](../code/TernaryMagic.lean), [goal_values](../code/TernaryIndex.lean) | Relative phases, a flat basis, absence of eigenlabels, and all four ordered squared magnitudes for each target. |
| Lemma 5.1 | [classification](../code/TernaryClassify.lean), [sorting_formula, sorting_invariant, sorting_flip](../code/TernarySign.lean) | Arbitrary pairs of equatorial qutrits with equal multisets, even with repeated entries. For distinct entries the sign is (−1) to the number of inversions. Conjugation negates that sign. |
| First measurement | [prescribed, first_syndromes](../code/TernaryPrescription.lean), [initial](../code/TernaryWeightRows.lean) | All nonzero prescribed directions for four, five and six copies, the fixed and adaptive values, and separate contributions of the first outcomes for the equatorial objective. Values in the integer file have denominator 6ⁿ. |
| Section 7 | [phase_protocol](../code/TernaryInjection.lean), [tilted_powers](../code/TernaryPowers.lean), [phase_density](../code/TernaryAttain.lean) | Injection of the phase gate succeeds with probability 7/32 including a reference register. The equality projection on k inputs costs a conditional factor of 3 to the power 1−k. Positive powers are reachable from 6k copies and approximate every unit phase. No gate optimality is asserted. |

## From instruments to the finite search

[Schedule](../code/AbelSchedule.lean) specifies the operations before the final record-dependent correction. [Static and Run](../code/AbelTrial.lean) distinguish a fixed schedule from an adaptive sequence. A nonzero stabilizer-preserving branch has an input check group, an output group of forced observables and a relation on Pauli labels. [Composition](../code/AbelCompose.lean) and [the input effect](../code/AbelEffect.lean) are proved for the actual maps. In particular a nonzero branch has a Gram matrix equal to a positive scalar times the projector onto a signed code. No dimension bound on auxiliary systems is needed.

For a fixed schedule the unsigned relation is common to all nonzero records. [Static.sectors](../code/AbelResolution.lean) bounds the sum for this one subspace. For adaptive schedules [Barrier.bound](../code/AbelPotential.lean) accounts for all competing outcomes together, including random changes of encoding. [Code resolution](../code/AbelInstrument.lean) and [calibration](../code/TernaryTask.lean) use the unnormalized weights. The [lower construction](../code/AbelWinning.lean) decodes complete subspaces, with a common physical schedule for all their signs. [Trimming](../code/AbelPartial.lean) keeps the weights of a coarse success whose pure output is unchanged when the environment is read out. [Streams](../code/AbelStream.lean) describe arbitrarily long records by unfolding one step at a time. Their finite truncations converge, so even an unbounded adaptive runtime cannot improve the table.

## Verified enumeration

In the joint release, [PureMarginal](../code/AbelPartial.lean) names the rank-one output condition on the reduced density matrix. This avoids a collision with the quotient notation in the second paper. In [the qutrit label convention](../code/TernaryLab.lean) the shift label carries a minus sign because the general operator acts on the argument of the amplitude function. The state convention is X|j⟩ = |j+1⟩, and the syndrome s in the replay files means eigenvalue ω^(−s). The [first-measurement rows](../code/TernaryWeightRows.lean) give joint probabilities after division by 6ⁿ. They are not conditional on observing the first outcome.

The new proof uses a second enumeration in the phase space of the original input. [Coverage](../code/TernaryCover.lean) checks descent under explicit symmetries, including every possible next direction. [Edges](../code/TernaryEdges.lean) and [changes of frame](../code/TernaryRelation.lean) transport the signs. [The recursion](../code/TernaryGame.lean) separates optimization over a common next direction from a separate optimization at each syndrome. [The terminal readout](../code/TernaryLogical.lean) is connected to the physical output on either side of this recursion. [The exact values](../code/TernaryBounds.lean) use the generated modules in formal/lean. At six inputs the numbers of nodes at ranks zero through five are 1, 6, 47, 234, 545 and 274.

The Python generators can be inspected independently. Their outputs are conjectured certificates until the Lean predicates accept them and the soundness theorems apply. No generator, compiled integer search, precomputed optimum, legacy 4,301-node diagram or numerical tolerance enters the trust base. The earlier programs and explicit policy replays provide additional checks. The proof need not verify their source code or use their particular representatives.

The single-paper run selects 456 modules. For the shorter transcription and amplitude checks, Python 3.12 with its standard library suffices. From either archive root, with Lean and mathlib pinned as in the full audit, run the following.

```sh
python3 -B formal/script/check_strange_tables.py
python3 -B code/replay.py
python3 -B code/phase_replay.py
PROOF_ROOTS=PaperStrange PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py /path/to/mathlib formal/lean code
```
