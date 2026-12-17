import PrimeSupport
import PrimeExact
import PrimeStrange
import ShearEquality
import ExtractionInstrument

/- Entry point for the odd-prime paper. All numerical rates here are
in bits per copy and all bounds quantify over the joint Hilbert space. -/
open Finset Real RankTransfer Fidelity Weyl RegisterPath Postselect
open scoped Classical
namespace Planar
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
local notation "F" => ZMod p

theorem cubic_in_bits (odd : (2:F)≠0) {r : ℝ}
    (h : ∀ m, 0 < m → CubicEstimate p m (r*log 2))
    (v : (Fin n → Triple p) → ℂ) (hv : v≠0) :
    fidelity (copies n (cubicUnit p)) v ≤ rank p v * (2:ℝ)^(-(r*n)) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  convert bound_fidelity odd (normalized_cubic odd h n) v hv using 3
  ring

theorem cubic_three (corr : WireCorrelation (rectangles S)) (graph : Graphs S 3)
    (v : (Fin n → Triple 3) → ℂ) (hv : v≠0) :
    fidelity (copies n (cubicUnit 3)) v ≤ rank 3 v * (2:ℝ)^(-((7:ℝ)/1000*n)) :=
  cubic_in_bits (by decide) (fun _ hn => cubic_qutrit S corr graph hn) v hv

theorem residue_fidelity (corr : WireCorrelation (rectangles S)) (odd : (2:F)≠0)
    (v : (Fin n → Triple p) → ℂ) (hv : v≠0) :
    fidelity (copies n (cubicUnit p)) v ≤ rank p v * (2:ℝ)^(-((22:ℝ)/10000*n)) :=
  cubic_in_bits odd (fun _ hn => uniform_residue S corr odd hn) v hv

include S in
theorem residue_rank (odd : (2:F)≠0) (n : ℕ) :
    (2:ℝ)^((n:ℝ)/100) ≤ rank p (copies n (cubicUnit p)) := by
  have h := exact_anchor odd (uniform_exact S odd)
    (of_rays (rank_spec odd (copies n (cubic (p:=p)))) odd)
  rw [Fintype.card_fin] at h
  rw [copies_unit,normalized_rank odd (pow_ne_zero _ (normal_ne _)),
    rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  convert h using 2
  ring

theorem common_fidelity (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F)≠0) (v : (Fin n → Triple p) → ℂ) (hv : v≠0) :
    fidelity (copies n (cubicUnit p)) v ≤ rank p v * (2:ℝ)^(-((1:ℝ)/200*n)) :=
  cubic_in_bits odd (fun _ hn => uniform_approx S corr graph odd hn) v hv

end
end Planar

#print axioms Planar.pure_products
#print axioms Planar.cubic_fidelity
#print axioms Planar.cubic_three
#print axioms Planar.exact_rank
#print axioms RegisterPath.normalized_extraction
#print axioms Planar.exact_products
#print axioms PrimeWitness.shear_law
#print axioms Planar.shear_price_eq
#print axioms Planar.shear_criterion
#print axioms Planar.grouped_supports
#print axioms Planar.omitted_shears
#print axioms Planar.residue_fidelity
#print axioms Planar.residue_rank
#print axioms Planar.Switch.valid
#print axioms Planar.common_fidelity
#print axioms AffinePhase.reduce_block
#print axioms DirectFilter.reject
#print axioms DirectFilter.remove_point
#print axioms Weyl.compare
#print axioms Weyl.alpha_eq_one
#print axioms Weyl.compression
#print axioms Qutrit.strange_rank
