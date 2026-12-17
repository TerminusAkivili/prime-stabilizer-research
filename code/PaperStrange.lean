import TernaryAttain
import TernaryClassify
import TernaryDiscard
import TernaryPrescription
import TernarySign
import TernaryStabilizer

/-! # Single-batch equatorial outputs of Strange states

See checks/strange-lean.md for the statements and their relation to the paper.
The main bounds are greatest values in circuit models. The independent
integer computation in this dependency closure works with signed subspaces
of the *original* input. It does not use the legacy score diagram. -/

#print axioms Ternary.strange_optimal
#print axioms Ternary.coarse_optimal
#print axioms Ternary.exhaustive
#print axioms Ternary.reaches_iff
#print axioms Ternary.separate
#print axioms Ternary.calibrated
#print axioms Ternary.infinite_records
#print axioms Ternary.prescribed
#print axioms Ternary.first_syndromes
#print axioms Ternary.flat_stabilizer
#print axioms Ternary.classification
#print axioms Ternary.sorting_formula
#print axioms Ternary.sorting_invariant
#print axioms Ternary.sorting_flip
#print axioms Ternary.parity_separates
#print axioms Ternary.phase_protocol
#print axioms Ternary.tilted_powers
#print axioms Ternary.phase_density
#print axioms Ternary.flags
#print axioms Ternary.no_others
#print axioms AbelPauli.Stream.limit
#print axioms AbelPauli.Static.sectors
#print axioms AbelPauli.Barrier.bound
#print axioms AbelPauli.Decodable.fixed
#print axioms StrangePhase.infinite_order

