import PlanarRisk
open Finset Real RankTransfer Amplification Filter
open scoped BigOperators
namespace Planar
noncomputable section

def WithRisk (m k t : ℕ) (B r D : ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) = m*((k:ℝ)+B) → exp (r*m)*risk m n t D ≤ 1/16

theorem small_risk (k t : ℕ) {B r D : ℝ} (hB : 0 ≤ B) (gap : r < D) :
    ∀ᶠ m : ℕ in atTop, WithRisk m k t B r D := by
  let c := exp 1*((k:ℝ)+B+1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [absorb_polynomial (sub_pos.mpr gap) (t*2+1)
    (show 0 < 16*(c^t)^2 by positivity)] with m hm
  intro n hn
  let x := (m:ℝ)+1
  have major : prefactor n t ≤ (c*x)^t := by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ exp 1 * ((n:ℝ)+1))
    unfold c x
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [hn]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) k]
  have h : 16*(prefactor n t)^2 * x ≤ exp ((m:ℝ)*(D-r)) := by
    refine le_trans ?_ hm
    have hx : 0 ≤ x := by unfold x; positivity
    have hp : 0 ≤ prefactor n t := by unfold prefactor; positivity
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp major 2) (by norm_num : (0:ℝ) ≤ 16)) hx)
    rw [mul_pow,pow_succ _ (t*2),pow_mul]
    exact le_of_eq (by unfold x; ring)
  have e : exp ((m:ℝ)*(D-r))*exp (r*m)*exp (-(m:ℝ)*D) = 1 := by
    rw [← exp_add,← exp_add,show (m:ℝ)*(D-r)+r*m+ -(m:ℝ)*D=0 by ring,exp_zero]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (exp_pos (r*m)).le) (exp_pos (-(m:ℝ)*D)).le
  rw [e] at hh
  unfold risk
  dsimp [x] at hh
  linarith

variable {K E C Z Q X J : Type} {m b : ℕ}
  [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] [Zero E]
  [Fintype C] [Fintype Z] [Fintype Q] [Fintype X] [Fintype J]
  [Nonempty (Slots K m b)] [Nonempty C] [Nonempty Z] [Nonempty J]
  {s : Schedule K E} {G : Machine K E C Z Q X m b}
  {A B ρ l D r : ℝ} {S : C → Pair Q → Finset (Fin m)}

theorem error_records (aG : Action s G) (h : TestsBound s S b A B ρ l D)
    (hr : WithRisk m (Fintype.card K) (Fintype.card E) B r D)
    (hq : (Fintype.card Q:ℝ) ≤ exp (r*m))
    (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ) (hy : y 0 = 1)
    (dy : distanceSq y (delta 0) ≤ 1/100) :
    (∑ j : Record K C Z J m b, distanceSq (wire Q X) (side G T y j - remove s G T y l S j)) ≤
      Fintype.card (Record K C Z J m b)*mass (wire Q X)/8 := by
  rw [mul_div_assoc,← avg_le_iff]
  apply (risk_total aG h T y hy).trans
  let n := Fintype.card (Slots K m b)
  have hn : (n:ℝ)=m*((Fintype.card K:ℝ)+B) := by
    simp [n,h.hb,mul_add]
  let R := (Fintype.card Q:ℝ)*risk m n (Fintype.card E) D
  have le : R ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right hq (risk_pos _ _ _ _).le).trans (hr n hn)
  have my : mass y ≤ 101/100 := by rw [pivot_mass y hy]; linarith
  rw [div_eq_mul_one_div (mass _)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  change mass y^2-1+mass y^2*R ≤ _
  linarith [pow_le_pow_left₀ (mass_nonneg _) my 2,mul_le_mul_of_nonneg_left le (sq_nonneg (mass y))]

end
end Planar
#print axioms Planar.small_risk
#print axioms Planar.error_records

