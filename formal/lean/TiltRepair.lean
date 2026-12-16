/- Error-tilting factor for the five-gate residue construction.
This file proves the sharp range of the one-site sign inequality, and
isolates a counterexample to the unrestricted intermediate calculation.
The no-error exact case uses no tilt. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TiltRepair

noncomputable def A (a : ℝ) := (10*a+1)/9
noncomputable def tilt (a k e : ℝ) := (7*k/6+e)*A a - k/6 - 5*a*e

theorem identity (a k e : ℝ) :
    tilt a k e = (k-3*e)*(7*A a-1)/6 := by
  unfold tilt A
  ring

theorem repaired {a k e : ℝ} (ha : (1:ℝ)/35 ≤ a) (hk : k ≤ 3*e) :
    tilt a k e ≤ 0 := by
  rw [identity]
  have hp : 0 ≤ 7*A a-1 := by unfold A; linarith
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hp) (by norm_num)

theorem threshold (a : ℝ) :
    (tilt a 1 (2/3) ≤ 0 ∧ tilt a 2 1 ≤ 0 ∧ tilt a 3 1 ≤ 0) ↔ 1/35 ≤ a := by
  constructor
  · intro h
    have h₁ := h.1
    unfold tilt A at h₁
    linarith
  · intro h
    exact ⟨repaired h (by norm_num), repaired h (by norm_num), repaired h (by norm_num)⟩

theorem old_step_fails : tilt (1/100) 1 (2/3) = 13/540 ∧ (0:ℝ)<13/540 := by
  norm_num [tilt,A]

theorem witnesses : (1:ℝ)/35 ≤ 4658/10000 ∧ (1:ℝ)/35 ≤ 466/1000 ∧
    (1:ℝ)/35 ≤ 49/100 ∧ (1:ℝ)/35 ≤ 46/100 := by norm_num

#print axioms threshold
#print axioms old_step_fails
end TiltRepair
