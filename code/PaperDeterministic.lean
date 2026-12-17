import ExactChoi
import ExactSpectrum
import QuadraticCases
import SpecStrict

/-! # Deterministic synthesis with chosen pure catalysts

The two classification statements quantify over finite circuits with a
bounded supply of cubic states. Exact synthesis, real symmetric lifts,
Hermitian completion and the squarefree three-square criterion are proved
in the dependency graph.
See checks/deterministic-lean.md for the statement and dependency map. -/

#print axioms Synthesis.synthesis
#print axioms Synthesis.deterministic_state
#print axioms Synthesis.deterministic_channel
#print axioms Synthesis.prepares_iff
#print axioms Synthesis.channel_iff
#print axioms Synthesis.choi_necessary
#print axioms Synthesis.choi_sufficient
#print axioms Synthesis.Certain.admissible
#print axioms Synthesis.localized_integral
#print axioms Synthesis.Gram.localized
#print axioms Synthesis.Gram.symmetric_lift
#print axioms Synthesis.Spectral.chart
#print axioms Synthesis.Spectral.strict
#print axioms Synthesis.Spectral.completion
#print axioms Synthesis.RealLift.real_witness
#print axioms Synthesis.simultaneous
#print axioms Synthesis.Concurrent.normal
#print axioms Synthesis.admissible_isometry
#print axioms Synthesis.restricted
#print axioms Synthesis.Catalyzes.spectator
#print axioms Synthesis.Catalyzes.discard
#print axioms Synthesis.unconditional_two
#print axioms Synthesis.unconditional_three
#print axioms Synthesis.Example.eigenvalues
#print axioms Synthesis.Example.polynomials
#print axioms Synthesis.Example.isometry
#print axioms Synthesis.Example.fixed
#print axioms Synthesis.Qubit.one_impossible
#print axioms Synthesis.Qubit.exact_trial
#print axioms Synthesis.Qubit.herald_iff
#print axioms Synthesis.Qubit.sure_iff
#print axioms Synthesis.Qubit.quadratic
#print axioms Synthesis.Qubit.two_case
#print axioms Synthesis.Qubit.three_case
#print axioms Synthesis.Qubit.seven_case

