import RateDiff3
import RateDiff5
import RateDiff7
import RateDiff11
import RateDiff13
import RateCoin3
import RateCoin5
import RateCoin7
import RateCoin11
import RateCoin13
import RateCoin17
import RateCoin37
import RateExactCoin3
import RateExactCoin5
import RateExactDiff
import Mathlib.Tactic.IntervalCases

/- The homogeneous statement quantifies over arbitrary finite
decompositions in the full affine-quadratic dictionary, with zero
terms allowed. The factors of log 2 convert bits to natural units. -/
open Finset Real RankTransfer CubicBound
namespace Planar
open Bounds
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
    {a b : ℝ}
local notation "F" => ZMod p

theorem CubicEstimate.lower (h : CubicEstimate p n a) (e : b ≤ a) : CubicEstimate p n b := by
  intro K _ y hy
  apply (h K y hy).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  exact (inv_le_inv₀ (exp_pos _) (exp_pos _)).mpr
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)))

theorem odd_prime (odd : (2:F)≠0) : 2 < p := by
  apply lt_of_le_of_ne (Fact.out : p.Prime).two_le
  intro h
  subst p
  exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2))

theorem regimes (odd : (2:F)≠0) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ (17 ≤ p ∧ p ≤ 31) ∨ 37 ≤ p := by
  by_cases h : 37 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hp := odd_prime odd
  have ha : p.Prime := Fact.out
  interval_cases p <;> revert ha <;> decide

theorem above (corr : WireCorrelation (rectangles S)) (odd : (2:F)≠0) (hn : 0 < n)
    (hp : (17 ≤ p ∧ p ≤ 31) ∨ 37 ≤ p) :
    CubicEstimate p n (1/200*log 2) := by
  rcases hp with h|h
  · exact boundCoin17 S h.1 h.2 hn odd corr
  exact boundCoin37 S h hn odd corr

/-- Theorem 4.1, approximation using the residue program alone. -/
theorem uniform_residue (corr : WireCorrelation (rectangles S)) (odd : (2:F)≠0)
    (hn : 0 < n) : CubicEstimate p n (22/10000*log 2) := by
  have h : (22:ℝ)/10000=11/5000 := by norm_num
  rw [h]
  rcases regimes odd with rfl|rfl|rfl|rfl|rfl|h
  · exact boundCoin3 S hn odd corr
  · exact boundCoin5 S hn odd corr
  · exact boundCoin7 S hn odd corr
  · exact boundCoin11 S hn odd corr
  · exact boundCoin13 S hn odd corr
  exact (above S corr odd hn h).lower
    (mul_le_mul_of_nonneg_right (by norm_num) (log_pos (by norm_num)).le)

include S in
/-- Theorem 4.1, exact rank using only the ordinary spectrum. -/
theorem uniform_exact (odd : (2:F)≠0) : ExactCubic p n (1/100*log 2) := by
  by_cases hp : p=3
  · subst p; exact boundExactCoin3 S odd
  have h := regimes odd
  exact boundExactCoin5 S (by omega) odd

/-- Corollary 4.3. -/
theorem uniform_approx (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F)≠0) (hn : 0 < n) : CubicEstimate p n (1/200*log 2) := by
  rcases regimes odd with rfl|rfl|rfl|rfl|rfl|h
  · exact (boundDiff3 S hn odd corr graph).lower
      (mul_le_mul_of_nonneg_right (by norm_num) (log_pos (by norm_num)).le)
  · exact boundDiff5 S hn odd corr graph
  · exact boundDiff7 S hn odd corr graph
  · exact boundDiff11 S hn odd corr graph
  · exact boundDiff13 S hn odd corr graph
  exact above S corr odd hn h

def approxBits (p : ℕ) : ℝ := max (1/(64*p)) (1/200)
def exactBits (p : ℕ) : ℝ := max (1/(10*p)) (1/100)

/-- Theorem 1.2 with no assumed Scheme, circuit estimate, rate
inequality, or unproved choice of an infinite sequence of codes. -/
theorem cubic_phase (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F)≠0) (hn : 0 < n) : CubicEstimate p n (approxBits p*log 2) := by
  by_cases h : p=3
  · subst p
    apply (boundDiff3 S hn odd corr graph).lower
    exact mul_le_mul_of_nonneg_right (by norm_num [approxBits]) (log_pos (by norm_num)).le
  have ht := odd_prime odd
  have hp : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  rw [approxBits,max_eq_right (by
    rw [div_le_div_iff₀ (by linarith : 0 < (64:ℝ)*p) (by norm_num)]
    linarith)]
  exact uniform_approx S corr graph odd hn

theorem cubic_qutrit (corr : WireCorrelation (rectangles S)) (graph : Graphs S 3)
    (hn : 0 < n) : CubicEstimate 3 n (7/1000*log 2) :=
  boundDiff3 S hn (by decide) corr graph

theorem cubic_exact (graph : Graphs S p) (odd : (2:F)≠0) :
    ExactCubic p n (exactBits p*log 2) := by
  unfold exactBits
  rcases le_total (1/(10*(p:ℝ))) (1/100) with h|h
  · rw [max_eq_right h]
    exact uniform_exact S odd
  rw [max_eq_left h]
  exact boundExactDiff S graph odd
end
end Planar
#print axioms Planar.uniform_residue
#print axioms Planar.uniform_exact
#print axioms Planar.cubic_phase
#print axioms Planar.cubic_qutrit
#print axioms Planar.cubic_exact
