import SquareDecoder
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity Postselect Real
open scoped Classical
namespace Qutrit
noncomputable section
local notation "F" => ZMod 3
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)
local notation "P" => (ZMod 3 × ZMod 3)
variable {δ : ℝ}

def mix : Triple 3 ≃ Triple 3 where
  toFun z := (z.1+z.2.1,z.1-z.2.1,z.2.2)
  invFun z := ((z.1+z.2.1)/2,(z.1-z.2.1)/2,z.2.2)
  left_inv := by
    have h : (2:F)≠0 := by decide
    rintro ⟨a,b,c⟩
    simp; constructor <;> field_simp <;> ring
  right_inv := by
    have h : (2:F)≠0 := by decide
    rintro ⟨a,b,c⟩
    simp; constructor <;> field_simp <;> ring

theorem mix_aff : Gauss.Aff mix := by
  intro x y; simp [mix]; constructor <;> ring

theorem graph_mass : mass graph=3 := by
  rw [mass,Fintype.sum_prod_type]
  simp only [graph,apply_ite (fun z : ℂ => ‖z‖^2),norm_one,norm_zero,one_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_ite_eq,mem_univ,ite_true]
  simp [ZMod.card]

theorem evaluate (j : F) (z : Triple 3) :
    act (convertGraph j) (outer graph graph) (mix z) = normal F * normal F * cubic z := by
  have e : (z.1+z.2.1)^2-(z.1-z.2.1)^2 = z.1*z.2.1 := by
    calc
      _ = 4*(z.1*z.2.1) := by ring
      _ = _ := by rw [show (4:F)=1 by decide,one_mul]
  simp only [act,convertGraph,outer,graph,Fintype.sum_prod_type,Prod.mk.injEq,
    ite_and,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,sum_ite_eq,
    mem_univ,ite_true]
  simp [coeff,mix,e,cubic]

theorem outcome (δ : ℝ) (j : F) :
    Good 3 δ (act (convertGraph j) (outer graph graph))
      (mass (act (convertGraph j) (outer graph graph)) * exp (-δ)) := by
  let d := normal F*normal F
  have e (z : Triple 3) : act (convertGraph j) (outer graph graph) (mix z) =
      (d • cubic) z := evaluate j z
  rw [mass_move mix e,mass_scale,mul_assoc]
  exact ((Good.cubic_one 3 δ).scale d).move mix mix_aff e

theorem square_rate (δ : ℝ) : Stable 3 δ graph (3*exp (-δ/2)) := by
  have h := graph_gate.good (fun j => outcome δ j)
  rw [← sum_mul,graph_gate.conserves,mass_outer,graph_mass] at h
  apply Stable.unwrap (by decide : 0 < 2) (by positivity)
  rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-δ/2) = -δ by push_cast; ring,
    sq (3:ℝ)]
  exact (h.pull (finTwoArrowEquiv P)
    (by intro x y; ext <;> simp [finTwoArrowEquiv])
    (g:=copies 2 graph) (by intro y; rw [copies,Fin.prod_univ_two]; rfl)).stable

end
end Qutrit
#print axioms Qutrit.square_rate
