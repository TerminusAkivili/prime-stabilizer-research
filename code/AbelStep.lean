import AbelProgress
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Stopping
variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)
variable (l : Lift H) (f : X → ℂ)
variable (iso : H ≤ perp H)

variable {n : ℕ} (e : Fin n ≃ SampleSpace H p)
def refWeight (_ : Fin n) : ℝ := (n:ℝ)⁻¹

theorem expectation {I : Type} [Fintype I] (a : Fin n ≃ I) (h : I → ℝ) :
    E refWeight (fun i => h (a i)) = (Fintype.card I:ℝ)⁻¹ * ∑ i,h i := by
  have k : Fintype.card I=n := (Fintype.card_congr a.symm).trans (Fintype.card_fin _)
  rw [E,k,← a.sum_comp h]
  simp only [refWeight,mul_sum]

variable [Nonempty (Draw H)]
include iso in
theorem step (hf : mass f=1) {y : ℝ} (hy : 0≤y) :
    Step p (fourthCost p) (l.stage f y) refWeight (fun i => likelihood hp l f (e i))
      (fun i => l.stage (result hp l f (e i)) (y*likelihood hp l f (e i))) := by
  have pos : 0<(Fintype.card (SampleSpace H p):ℝ) := by positivity
  have h : 0<(n:ℝ) := by
    have t := Fintype.card_congr e.symm
    rw [Fintype.card_fin] at t
    rwa [← t]
  refine ⟨fun _ => inv_nonneg.mpr h.le,?_,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [refWeight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ h.ne']
  · rw [expectation e (likelihood hp l f),first hp l f hf,inv_mul_cancel₀ pos.ne']
  · rw [expectation e (fun r => (likelihood hp l f r - 1)^2)]
    exact (inv_mul_le_iff₀ pos).mpr (variance hp l f hf)
  · rw [expectation e (fun r => likelihood hp l f r ^ 4 *
      (l.stage (result hp l f r) (y*likelihood hp l f r)).alpha)]
    exact (inv_mul_le_iff₀ pos).mpr (fourth hp l f hf)
  · rw [expectation e (fun r => B (l.stage (result hp l f r) (y*likelihood hp l f r))),
      drift_sum l f hp iso,inv_mul_cancel_left₀ pos.ne']
  · intro i
    rw [next_B]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (A_le hp l f iso _ _) (sq_nonneg _)) (sq_nonneg _)
  · exact fun i => mul_le_of_le_one_right (Nat.cast_nonneg _) (le_one hp l f hf (e i))
  intro i
  exact ⟨mul_nonneg hy (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _)),
    sum_nonneg (fun _ _ => sq_nonneg _), alpha_nn _,alpha_le (unit hp l f _)⟩

theorem step_save (d : ℕ) {γ : ℝ} (hg : 0<γ) (hf : mass f=1) :
    (∑ i, refWeight i * likelihood hp l f (e i) * saving d γ (result hp l f (e i))) ≤
    saving d γ f := by
  have pos : 0<(Fintype.card (SampleSpace H p):ℝ) := by positivity
  simp only [mul_assoc]
  rw [← E,expectation e (fun r => likelihood hp l f r * saving d γ (result hp l f r))]
  exact (inv_mul_le_iff₀ pos).mpr (save hp l f d hg hf)
end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.step
#print axioms AbelPauli.Draw.step_save
