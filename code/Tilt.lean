/- The one-triple multiplier in the five-gate comparison.
   The scaled, unconditioned expression includes the second-gate discount
   at useful and non-useful positions. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ResidueProgram
noncomputable section
def tilt (a : ℝ) := (10*a+1)/9

def excess (a k e : ℝ) := (7*k/6 + e)*tilt a - k/6 - 5*a*e

theorem factor (a k e : ℝ) :
    excess a k e = (k-3*e)*(7*tilt a-1)/6 := by
  unfold excess tilt
  ring

theorem nonpositive {a k e : ℝ} (ha : 1/35 ≤ a) (hk : k ≤ 3*e) :
    excess a k e ≤ 0 := by
  rw [factor]
  have m : 0 ≤ 7*tilt a-1 := by unfold tilt; linarith
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) m) (by norm_num)

theorem necessary_and_sufficient (a : ℝ) :
    (∀ k : ℕ, k ≤ 3 → excess a k (min (2*(k:ℝ)/3) 1) ≤ 0) ↔ 1/35 ≤ a := by
  constructor
  · intro h
    have q := h 1 (by decide)
    norm_num [excess,tilt,min_def] at q
    linarith
  · intro ha k hk
    apply nonpositive ha
    have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    have hz : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    rcases le_total (2*(k:ℝ)/3) 1 with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

theorem rejected_parameter : excess (1/100) 1 (2/3) = 13/540 := by
  norm_num [excess,tilt]

def multiplier (a k e f : ℝ) : ℝ :=
  let t := 1 + tilt a / f
  (5*a*(1-e) + 3*(1 + k/3*f*(t-1)) +
    ((1-k/3)+k/3*(1+f*(t-1))/2) + (1+e*f*(t-1))) / (5*(1+a))

theorem multiplier_le_one {a k e f : ℝ} (ha : 1/35 ≤ a) (hk : k ≤ 3*e)
    (hf : 0 < f) : multiplier a k e f ≤ 1 := by
  have hm : 0 < 5*(1+a) := by linarith
  have h := nonpositive ha hk
  have E : multiplier a k e f = 1 + excess a k e / (5*(1+a)) := by
    have han : 1+a ≠ 0 := by linarith
    unfold multiplier excess
    dsimp only
    field_simp
    ring
  rw [E]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h hm.le)

end
end ResidueProgram
