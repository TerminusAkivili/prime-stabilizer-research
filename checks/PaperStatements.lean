import PaperPrime
import PaperComposite
import PaperStrange

/- Each line group follows the numbering in the three papers.
The declarations themselves are imported from the proofs. -/

-- Odd prime dimension
-- 1.1
#check Planar.pure_products
-- 1.2
#check Planar.cubic_fidelity
#check Planar.cubic_three
#check Planar.exact_rank
#print Planar.approxBits
#print Planar.exactBits
-- 1.3
#check RegisterPath.normalized_extraction
#print RegisterPath.count
-- 1.4
#check Planar.exact_from_cubics
#check Planar.exact_products
-- 2.1
#check PrimeWitness.shear_law
#check Planar.shear_price_eq
-- 3.1
#check Planar.shear_criterion
#check Planar.cubic_in_bits
-- 3.2
#check Planar.grouped_supports
-- 3.3
#check Planar.omitted_shears
#check Planar.discarded_terms
-- 4.1
#check Planar.residue_fidelity
#check Planar.residue_rank
#check Planar.residue_criterion
-- 4.2
#check Planar.Switch.valid
-- 4.3
#check Planar.common_fidelity
-- 5.1
#check AffinePhase.reduce_block
#check PauliLine.of_ray
#check PauliLine.to_ray
-- 5.2
#check DirectFilter.remove_point
#check DirectFilter.reject
-- 6.1
#check Weyl.compare
#check Weyl.alpha_eq_one
-- 6.2
#check Weyl.compression
-- 6.3
#check Qutrit.strange_rank

-- Finite abelian systems
-- 1.1
#check AbelPauli.one_copy_full
#check AbelPauli.Route.safe
#check AbelPauli.Route.power
#check AbelPauli.one_copy
-- 5.1
#check AbelPauli.physical_conversion
#check AbelPauli.scores_eq
#check AbelPauli.can_iff
#check AbelPauli.uniform_conversion
-- 5.2
#check AbelPauli.Channel.records
#check AbelPauli.Channel.mean
-- 5.3
#check AbelPauli.Draw.one_measurement
#check AbelPauli.Draw.logical
#check AbelPauli.Draw.variance_exact
#check AbelPauli.push_alpha
-- 6.1
#check AbelPauli.large_sector
#check AbelPauli.make_tests
-- 7.1
#print AbelPauli.ExactInput
#check AbelPauli.exact_products
#check AbelPauli.exact_from_residue
#check AbelPauli.odd_exact
-- 7.2
#print AbelPauli.ApproxInput
#print AbelPauli.ProductEstimates
#check AbelPauli.approx_products
#check AbelPauli.approx_from_residue
#check AbelPauli.odd_approx

-- Strange states
-- Theorem 1.1 and the physical models
#print Ternary.fixedTable
#print Ternary.adaptiveTable
#check Ternary.strange_optimal
#check Ternary.coarse_optimal
#check Ternary.exhaustive
#check Ternary.reaches_iff
#check Ternary.separate
#check Ternary.calibrated
#check Ternary.infinite_records
#check Ternary.flags
#check Ternary.no_others
#check AbelPauli.Stream.limit
#check AbelPauli.Static.sectors
#check AbelPauli.Barrier.bound
#check AbelPauli.Decodable.fixed
-- Prescribed first measurement
#check Ternary.prescribed
#check Ternary.first_syndromes
#check Ternary.initial_ok
-- Lemma 5.1 and the flatness tests
#check Ternary.flat_stabilizer
#check Ternary.flat_iff
#check Ternary.magic_iff
#check Ternary.goal_values
#check Ternary.classification
#check Ternary.sorting_formula
#check Ternary.sorting_invariant
#check Ternary.sorting_flip
#check Ternary.parity_separates
-- Section 7
#check StrangePhase.infinite_order
#check Ternary.phase_protocol
#check Ternary.tilted_powers
#check Ternary.phase_density
