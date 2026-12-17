import PlanarTangent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real Set
namespace Planar.Entropy
noncomputable section

def variance (ρ : ℝ) := min ρ (1/2) * (1-min ρ (1/2))
def odds (ρ t : ℝ) := log (t/ρ)-log ((1-t)/(1-ρ))

variable {z ρ t : ℝ}

theorem variance_pos (h : 0 < ρ) : 0 < variance ρ := by
  unfold variance
  exact mul_pos (lt_min h (by norm_num)) (sub_pos.mpr ((min_le_right _ _).trans_lt (by norm_num)))

theorem variance_max (h : t ≤ ρ) : t*(1-t) ≤ variance ρ := by
  unfold variance
  rcases le_total ρ (1/2) with u|u
  · rw [min_eq_left u]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-ρ-t by linarith)]
  rw [min_eq_right u]
  nlinarith [sq_nonneg (t-1/2)]

theorem rise {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have h : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem odds_deriv (hp : 0 < ρ) (hp' : ρ < 1) (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (odds ρ) (1/(t*(1-t))) t := by
  have a := sub_pos.mpr hp'
  have b := sub_pos.mpr ht'
  have u := ((hasDerivAt_id' t).div_const ρ).log (div_pos ht hp).ne'
  have v := (((hasDerivAt_id' t).const_sub 1).div_const (1-ρ)).log (div_pos b a).ne'
  convert u.sub v using 1
  dsimp only
  field_simp
  ring

theorem rel_deriv (hp : 0 < ρ) (hp' : ρ < 1) (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (rel ρ) (odds ρ t) t := by
  have a := sub_pos.mpr hp'
  have b := sub_pos.mpr ht'
  have u := ((hasDerivAt_id' t).div_const ρ).log (div_pos ht hp).ne'
  have v := (((hasDerivAt_id' t).const_sub 1).div_const (1-ρ)).log (div_pos b a).ne'
  convert ((hasDerivAt_id' t).mul u).add (((hasDerivAt_id' t).const_sub 1).mul v) using 1
  unfold odds
  field_simp
  ring

theorem odds_upper (hp : 0 < ρ) (hp' : ρ < 1) (hz : 0 < z) (h : z ≤ ρ) :
    odds ρ z ≤ (z-ρ)/variance ρ := by
  let f (t : ℝ) := odds ρ t - (t-ρ)/variance ρ
  have e : f z ≤ f ρ := by
    apply rise (g:=fun t => 1/(t*(1-t))-1/variance ρ) h
    · intro t ht
      exact (odds_deriv hp hp' (hz.trans_le ht.1) (ht.2.trans_lt hp')).sub
        (((hasDerivAt_id' t).sub_const ρ).div_const _)
    · intro t ht
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one
        (mul_pos (hz.trans_le ht.1) (sub_pos.mpr (ht.2.trans_lt hp'))) (variance_max ht.2))
  have h₀ : f ρ=0 := by
    simp [f,odds,hp.ne',(sub_pos.mpr hp').ne']
  exact sub_nonpos.mp (e.trans_eq h₀)

theorem rel_lower (hp : 0 < ρ) (hp' : ρ < 1) (hz : 0 < z) (h : z ≤ ρ) :
    (z-ρ)^2/(2*variance ρ) ≤ rel ρ z := by
  let f (t : ℝ) := (t-ρ)^2/(2*variance ρ)-rel ρ t
  have e : f z ≤ f ρ := by
    apply rise (g:=fun t => (t-ρ)/variance ρ-odds ρ t) h
    · intro t ht
      have a : HasDerivAt (fun t => (t-ρ)^2/(2*variance ρ)) ((t-ρ)/variance ρ) t := by
        convert (((hasDerivAt_id' t).sub_const ρ).pow 2).div_const (2*variance ρ) using 1
        norm_num
        ring
      exact a.sub (rel_deriv hp hp' (hz.trans_le ht.1) (ht.2.trans_lt hp'))
    · intro t ht
      exact sub_nonneg.mpr (odds_upper hp hp' (hz.trans_le ht.1) ht.2)
  have h₀ : f ρ=0 := by simp [f,rel,hp.ne',(sub_pos.mpr hp').ne']
  exact sub_nonpos.mp (e.trans_eq h₀)
end
end Planar.Entropy
#print axioms Planar.Entropy.rel_lower
