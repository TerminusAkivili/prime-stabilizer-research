import ExactRoutes
open Real
namespace Planar.Bounds
noncomputable section

/-- Downward rounded repeated squaring in fixed point. The recursion is
tail recursive so the kernel only evaluates each square once. -/
def lower (scale : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => lower scale n (a*a/scale)

theorem square {b : ℕ} (hb : 0 < b) (z : ℕ) :
    ((↑(z*z/b : ℕ):ℝ)/b) ≤ ((z:ℝ)/b)^2 := by
  rw [div_pow,pow_two (b:ℝ),div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity),pow_two]
  exact_mod_cast Nat.div_mul_le_self (z*z) b

theorem steps {b : ℕ} (hb : 0 < b) (n z : ℕ) (x : ℝ) (h : z/b ≤ exp x) :
    (lower b n z:ℝ)/b ≤ exp (2^n*x) := by
  induction n generalizing z x with
  | zero => simpa [lower] using h
  | succ n ih =>
    rw [lower,pow_succ,mul_assoc]
    apply ih
    rw [two_mul,exp_add,← sq (exp x)]
    exact (square hb z).trans (pow_le_pow_left₀ (by positivity) h _)

def scale : ℕ := 1000000000000000000000000

theorem certificate {x y : ℝ} (z w : ℕ) (a : z/(scale:ℝ) ≤ 1+x/4294967296)
    (b : w ≤ lower scale 32 z) (c : y ≤ w/(scale:ℝ)) : y ≤ exp x := by
  have h : (0:ℝ) < scale := by unfold scale; norm_num
  have u := steps (b:=scale) (by unfold scale; decide) 32 z (x/4294967296)
    (a.trans (by linarith [Real.add_one_le_exp (x/4294967296)]))
  rw [show (2:ℝ)^32*(x/4294967296) = x by ring] at u
  exact c.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr b) h.le).trans u)

theorem reciprocal {x y : ℝ} (h : 0 < y) (b : 1/y ≤ exp (-x)) : exp x ≤ y := by
  rw [exp_neg,one_div] at b
  exact (inv_le_inv₀ h (exp_pos _)).mp b

theorem log_lower {x y : ℝ} (h : 0 < y) (b : 1/y ≤ exp (-x)) : x ≤ log y :=
  (le_log_iff_exp_le h).mpr (reciprocal h b)

theorem log_upper {x y : ℝ} (h : 0 < y) (b : y ≤ exp x) : log y ≤ x :=
  (log_le_iff_le_exp h).mpr b
end
end Planar.Bounds
#print axioms Planar.Bounds.certificate
