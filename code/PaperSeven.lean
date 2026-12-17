import HepFirstFull
import HepAverages
import SevenDecode

/-! # Universal concentration into CCZ from seven identical pure qubits

The main statements concern physical instruments, including refined
discards, arbitrary ancillary registers and terminating success records of
unbounded depth. See checks/seven-lean.md for the correspondence. -/

#print axioms Heptad.seven_optimal
#print axioms Heptad.witnesses
#print axioms Heptad.all_first
#print axioms Heptad.Question.first_general
#print axioms Heptad.Question.available_protocols
#print axioms Heptad.Question.feedback_iff
#print axioms Heptad.Question.projectors
#print axioms Heptad.impossible_branch
#print axioms Heptad.type_mem
#print axioms Heptad.types_nd
#print axioms Heptad.Axis.represent
#print axioms SevenFirst.counts
#print axioms Heptad.erases
#print axioms Heptad.Herald.line
#print axioms Heptad.Ready.necessary
#print axioms Heptad.Ready.pay
#print axioms Heptad.charted_iff
#print axioms Heptad.barrier
#print axioms Heptad.run_plan
#print axioms Heptad.fixed_bound
#print axioms Heptad.adaptive_limit
#print axioms Heptad.four_round
#print axioms Heptad.bothA_fixed
#print axioms Heptad.Spherical.means
#print axioms Heptad.diagonal_input
#print axioms SevenDecode.ccz
#print axioms SevenCircuit.witness
#print axioms AbelPauli.Stream.limit
#print axioms AbelPauli.Decodable.fixed
#print axioms AbelPauli.Static.sectors
#print axioms AbelPauli.Barrier.bound
