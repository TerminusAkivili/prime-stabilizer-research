import GaussPath
import PlanarInjection
open Finset Gauss
namespace Planar.Switch
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

/-- Branch bit, last Fourier variable, square root, scratch, shared output,
and Fourier variables 3, 2, 0, 1 in the order of distribution of the sums. -/
abbrev Hidden (R : Type) := R × R × R × R × R × R × R × R × R

def arguments (d : F) (a : Choices F) (s : Site F × Hidden F) : Labels p :=
  let (⟨t,_,y⟩,b,k₄,w,z,_,k₃,k₂,k₀,k₁) := s
  ![![t,t,k₀],![a.2.1.val⁻¹*b,b,a.2.1.val*k₁],![a.1.val⁻¹*w,w,a.1.val*k₂],
    ![a.1.val⁻¹ * factor d b,z,a.1.val*k₃],![-2*b,difD y,k₄]]

def pathPhase (d : F) (a : Choices F) (s : Site F × Hidden F) :=
  let (⟨_,x,y⟩,b,k₄,_,z,r,k₃,k₂,k₀,k₁) := s
  b*a.2.2.2 + (difD y-(1-2*b)*difD x)*a.2.2.1 +
    (-d*k₀-z*k₀) + (0*k₁-b*k₁) + (0*k₂-r*k₂) + (0*k₃-r*k₃) + (difD y*k₄-difD x*k₄)

def priceFactor (d : F) (a : Choices F) (s : Site F × Hidden F) :=
  ((if sumD s.1.2.1=sumD s.1.2.2 then (1:ℂ) else 0) *
    (((p:ℂ)⁻¹)^5 / 2)) * χ (pathPhase d a s)

set_option maxHeartbeats 1500000 in
theorem arguments_affine (d : F) (a : Choices F) : Aff (arguments d a) := by
  intro x y
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [arguments,factor,difD,-ZMod.inv_coe_unit] <;> ring

set_option maxHeartbeats 2000000 in
theorem price_form (d : F) (a : Choices F) : Form p (priceFactor d a) := by
  apply Form.mul
  · apply Form.mul _ (Form.const _ _)
    apply Form.delta <;> intro x y <;> simp [sumD] <;> ring
  · apply Form.phase
    intro x y
    simp [pathPhase,difD]
    ring

set_option maxHeartbeats 7000000 in
theorem evaluate_five (d t : F) (a : Choices F) (e : Labels p) (x y : Pair F) :
    body d t e a x y =
    ∑ h, priceFactor d a ((t,x,y),h)*basis e (arguments d a ((t,x,y),h)) := by
  by_cases hs : sumD x=sumD y
  · simp (config := {maxSteps := 300000}) only [body,if_pos hs,trialBit,rootTest,inject,scaled_component,sum_mul,mul_sum,
      sum_div,Fintype.sum_prod_type]
    iterate 9
      apply sum_congr rfl
      intro _ _
    simp [priceFactor,pathPhase,hs,AddChar.map_add_eq_mul,basis,Fin.prod_univ_succ,
      leaf,arguments,-ZMod.inv_coe_unit]
    ring
  · simp [body,priceFactor,hs]

def fivePaths (d : F) : Paths p (Fin 5) (Choices F) (Hidden F) (five p) (gate d) where
  tests _ := rfl
  correction a t := χ (-(digit d t*a.2.2.2))
  args := arguments d
  affine := arguments_affine d
  weight := priceFactor d
  quadratic := price_form d
  equation a t e x y := by rw [gate_eq,evaluate_five]

end
end Planar.Switch
#print axioms Planar.Switch.fivePaths
