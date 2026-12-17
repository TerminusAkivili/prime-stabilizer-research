# Strange states in Lean

[Paper](../manuscripts/strange/body.tex) · [Entry point](../code/PaperStrange.lean) · [Audit](../formal/script/parallel_audit.py)

The theorem concerns a single batch. The input to every protocol is the normalized tensor product of n copies of (0,1,−1). A qudit wire uses a finite additive group. The input and output here have exponent three. The physical primitives are in the namespace `AbelPauli`, the qutrit results in `Ternary`. There is no hypothesis about tensor geometry, search coverage, optimal policies or the response of an unspecified decoder.

| Statement | Declarations | Scope |
| --- | --- | --- |
| Theorem 1.1, probabilities | [strange_optimal](../code/TernaryMain.lean), [coarse_optimal](../code/TernaryDiscard.lean) | Two greatest values for each objective, including the complement of the three listed orbits. The latter theorem allows a pure marginal after discards and covers the zero-copy case too. |
| Theorem 1.1, list | [exhaustive, reaches_iff](../code/TernaryList.lean), [separate](../code/TernaryIndex.lean) | Every equatorial output of a spectator-preserving linear branch is in the list. Every listed ray is attained with nonzero probability by a physical branch, with a Clifford correction. All three orbits are different. |
| Sections 1 and 5 | [flat_stabilizer](../code/TernaryStabilizer.lean), [flat_iff, magic_iff](../code/TernaryMagic.lean), [goal_values](../code/TernaryIndex.lean) | Relative phases, a flat basis, absence of eigenlabels, and all four ordered squared magnitudes for each target. |
| Lemma 5.1 | [classification](../code/TernaryClassify.lean), [sorting_formula, sorting_invariant, sorting_flip](../code/TernarySign.lean) | Arbitrary pairs of equatorial qutrits with equal multisets, even with repeated entries. For distinct entries the sign is (−1) to the number of inversions. Conjugation negates that sign. |
| First measurement | [prescribed, first_syndromes](../code/TernaryPrescription.lean), [initial](../code/TernaryWeightRows.lean) | All nonzero prescribed directions for four, five and six copies, the fixed and adaptive values, and separate contributions of the first outcomes for the equatorial objective. Values in the integer file have denominator 6ⁿ. |
| Section 7 | [phase_protocol](../code/TernaryInjection.lean), [tilted_powers](../code/TernaryPowers.lean), [phase_density](../code/TernaryAttain.lean) | Injection of the phase gate succeeds with probability 7/32 including a reference register. The equality projection on k inputs costs a conditional factor of 3 to the power 1−k. Positive powers are reachable from 6k copies and approximate every unit phase. No gate optimality is asserted. |

## From instruments to the finite search

[Schedule](../code/AbelSchedule.lean) specifies the operations before the final record-dependent correction. [Static and Run](../code/AbelTrial.lean) distinguish a fixed schedule from an adaptive sequence. A nonzero stabilizer-preserving branch has an input check group, an output group of forced observables and a relation on Pauli labels. [Composition](../code/AbelCompose.lean) and [the input effect](../code/AbelEffect.lean) are proved for the actual maps. In particular a nonzero branch has a Gram matrix equal to a positive scalar times the projector onto a signed code. No dimension bound on auxiliary systems is needed.

For a fixed schedule the unsigned relation is common to all nonzero records. [Static.sectors](../code/AbelResolution.lean) bounds the sum for this one subspace. For adaptive schedules [Barrier.bound](../code/AbelPotential.lean) accounts for all competing outcomes together, including random changes of encoding. [Code resolution](../code/AbelInstrument.lean) and [calibration](../code/TernaryTask.lean) use the unnormalized weights. The [lower construction](../code/AbelWinning.lean) decodes complete subspaces, with a common physical schedule for all their signs. [Trimming](../code/AbelPartial.lean) keeps the weights of a coarse success whose pure output is unchanged when the environment is read out. [Streams](../code/AbelStream.lean) describe arbitrarily long records by unfolding one step at a time. Their finite truncations converge, so even an unbounded adaptive runtime cannot improve the table.

## Verified enumeration

The new proof uses a second enumeration in the phase space of the original input. [Coverage](../code/TernaryCover.lean) checks descent under explicit symmetries, including every possible next direction. [Edges](../code/TernaryEdges.lean) and [changes of frame](../code/TernaryRelation.lean) transport the signs. [The recursion](../code/TernaryGame.lean) separates optimization over a common next direction from a separate optimization at each syndrome. [The terminal readout](../code/TernaryLogical.lean) is connected to the physical output on either side of this recursion. [The exact values](../code/TernaryBounds.lean) use the generated modules in formal/lean. At six inputs the numbers of nodes at ranks zero through five are 1, 6, 47, 234, 545 and 274.

The Python generators can be inspected independently. Their outputs are conjectured certificates until the Lean predicates accept them and the soundness theorems apply. No generator, compiled integer search, precomputed optimum, legacy 4,301-node diagram or numerical tolerance enters the trust base. The earlier programs and explicit policy replays provide additional checks. The proof need not verify their source code or use their particular representatives.

Run from the repository root, with Lean and mathlib pinned as in the full audit.

```sh
PROOF_ROOTS=PaperStrange PROOF_JOBS=4 python3 formal/script/parallel_audit.py /path/to/mathlib formal/lean code
```
