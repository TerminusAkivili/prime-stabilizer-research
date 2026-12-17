import QuadraticRoot
import TripleComplete
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
open Matrix

theorem optimal_model (h : Squarefree d) :
    ∃ A : Matrix (Register 2 (length d)) (Register 2 (length d)) ℂ,Model d A := by
  by_cases e : d%8=7
  · obtain ⟨A,u⟩ := model_four d
    have v : Fintype.card Four=Fintype.card (Register 2 (length d)) := by
      simp [length,e,Four]
    exact ⟨_,u.relabel (Fintype.equivOfCardEq v)⟩
  obtain ⟨x,y,z,t⟩ := ThreeSquares.squarefree h e
  obtain ⟨A,u⟩ := model_three x y z t
  have v : Fintype.card (Unit ⊕ Unit)=Fintype.card (Register 2 (length d)) := by
    simp [length,e]
  exact ⟨_,u.relabel (Fintype.equivOfCardEq v)⟩

/-- The phase denominator (1+i) to the negative ell. -/
def amp (l : ℕ) := ((1+I)⁻¹:ℂ)^l

theorem inverse_phase : (1+I)⁻¹=(2:ℂ)⁻¹*piFac 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [piFac,root_I]
  linear_combination -I_sq / 2

theorem amp_ring (l : ℕ) : amp l∈ringP 2 := by
  rw [amp,inverse_phase]
  exact (ringP 2).pow_mem ((ringP 2).mul_mem (by simpa using inverse_R 2) (whole_sub (pi_mem 2))) _

theorem amp_product (l : ℕ) : conj (amp l)*amp l=((2:ℂ)^l)⁻¹ := by
  rw [amp,map_pow,map_inv₀,map_add,map_one,conj_I,← mul_pow,← mul_inv,
    show (1+-I)*(1+I)=2 from by linear_combination -I_sq,inv_pow]

theorem amp_mass (l : ℕ) : ‖amp l‖^2=((2:ℝ)^l)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,amp_product,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat]

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.optimal_model
#print axioms Synthesis.Qubit.amp_mass
