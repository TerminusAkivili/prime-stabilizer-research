import DecoderFourth

/- Change from the uniform reference law to the physical law.
The tangent at 1 gives y-y^4 ≤ 3(1-y). Only the positive part
matters since the conditional statistic is in [0,1]. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier

open Real

theorem physical_point {y a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    y*a ≤ y^4*a + 3*|y-1| := by
  have t : y-y^4 ≤ 3*|y-1| := by
    have e := mul_nonneg (sq_nonneg (y-1)) (show 0 ≤ (y+1)^2+2 by positivity)
    nlinarith [neg_le_abs (y-1)]
  have k := mul_le_mul_of_nonneg_right t ha
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 3*|y-1|) hb]

def err (p : ℕ) (d : ℕ) : ℝ := (4+(p:ℝ)^4)/√d

theorem physical (odd : (2:F)≠0) (hf : mass f=1) :
    (p:ℝ) * (∑ z : Record p X, score p (out z.1 z.2 f)) ≤
      Fintype.card (Record p X) * (alpha p f + err p (Fintype.card X)) := by
  have k (z : Record p X) :
      (p:ℝ)*score p (out z.1 z.2 f) ≤ fourth f z + 3*|density f z-1| := by
    rw [score,← mul_assoc]
    exact physical_point (y:=density f z) (alpha_nn p _) (normalized_le p _)
  have v := sum_le_sum (s:=univ) (fun z _ => k z)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum] at v
  apply v.trans
  apply (add_le_add (fourth_bound odd hf)
    (mul_le_mul_of_nonneg_left (first_abs odd hf) (by norm_num : (0:ℝ)≤3))).trans
  have hd : 1 ≤ (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos (α:=X)
  have h := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 1+(p:ℝ)^4)
    (by positivity : 0 < √(Fintype.card X:ℝ)) (show √(Fintype.card X:ℝ) ≤ Fintype.card X from
      le_of_sq_le_sq (by rw [sq_sqrt (by positivity)]; nlinarith) (Nat.cast_nonneg _))
  have u := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Record p X)))
  unfold err
  simp only [div_eq_mul_inv] at u ⊢
  linarith

variable (p X) in
def step : Record p X → Kernel (F × X) X := choice (gate (p:=p) (X:=X))

variable (p X) in
theorem step_gate : Gate p (step p X) := Fidelity.random (fun i => complete i)

variable (X) in
theorem step_drift (odd : (2:F)≠0) : Drift p (step p X) (err p (Fintype.card X)) := by
  intro f hf
  have e := physical odd hf
  have r : (Fintype.card (Record p X):ℝ)=p*(Fintype.card (Dir p X):ℝ) := by
    rw [Fintype.card_prod,ZMod.card,Nat.cast_mul,mul_comm]
  rw [r,mul_assoc] at e
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left e hp)
    (sq_nonneg ‖normal (Dir p X)‖)
  rw [← mul_assoc _ (Fintype.card (Dir p X):ℝ),normal_sq,one_mul] at h
  simp only [step,act_choice,score_scale,← Finset.mul_sum]
  exact h

variable (X) in
theorem decoder (odd : (2:F)≠0) :
    Gate p (step p X) ∧ Drift p (step p X) (err p (Fintype.card X)) :=
  ⟨step_gate _ _,step_drift _ odd⟩

end
end Weyl.Decode
#print axioms Weyl.Decode.decoder
