import EntropyMask
open Real Set
namespace Planar.Entropy
noncomputable section
variable {ρ s a z : ℝ}

def first (ρ a s : ℝ) := s*log (1+a/ρ)
def slope (ρ a s : ℝ) := first ρ a s-s*a/(a+ρ)
def exponent (ρ a s : ℝ) :=
  max (decay ρ (first ρ a s)) (ρ*first ρ a s-variance ρ*slope ρ a s^2/(2*(1-s)))

theorem tilt_log (hz : 0 < z) (ha : 0 ≤ a) (hp : 0 < ρ) :
    log ((z+a)/ρ) = log (z/ρ) + log (1+a/z) := by
  rw [← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

theorem balanced_top (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    lastValue ρ ρ ≤ baseValue ρ a s ρ := by
  have h := one_sub_inv_le_log_of_pos (div_pos (show 0 < ρ+a by positivity) hp)
  rw [inv_div] at h
  rw [baseValue,lastValue,div_self hp.ne',div_self (sub_pos.mpr hp').ne',log_one,
    mul_zero,zero_add]
  exact mul_nonneg hs (by linarith)

theorem balanced_bottom (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hs' : s < 1) : ∃ y, 0 < y ∧ y ≤ ρ ∧ baseValue ρ a s y ≤ lastValue ρ y := by
  let b := s*log ((ρ+a)/ρ)
  have hb : 0 ≤ b := mul_nonneg hs (log_nonneg ((one_le_div hp).mpr (by linarith)))
  let t := -b/(1-s)
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr hs'.le)
  let y := ρ*exp t
  have hy : 0 < y := mul_pos hp (exp_pos _)
  have he : y ≤ ρ := mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr ht)
  refine ⟨y,hy,he,le_trans ?_ (log_nonneg ((one_le_div (sub_pos.mpr hp')).mpr
    (by linarith : 1-ρ ≤ 1-y)))⟩
  have h₀ : (1-s)*log (y/ρ) = -b := by
    unfold y t
    rw [mul_div_cancel_left₀ _ hp.ne',log_exp,mul_div_cancel₀ _ (sub_pos.mpr hs').ne']
  have h₁ := log_le_log (div_pos (show 0<y+a by positivity) hp)
    (div_le_div_of_nonneg_right (add_le_add_left he a) hp.le)
  have h₂ : y/(y+a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [baseValue,h₀]
  unfold b
  nlinarith [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hs]

theorem exists_balanced (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hs' : s < 1) : ∃ z, 0 < z ∧ z ≤ ρ ∧ baseValue ρ a s z=lastValue ρ z := by
  obtain ⟨y,hy,hle,h⟩ := balanced_bottom hp hp' ha hs hs'
  let f (x : ℝ) := baseValue ρ a s x - lastValue ρ x
  have cont : ContinuousOn f (Icc y ρ) := by
    intro x hx
    have hx' := hy.trans_le hx.1
    have h₁ := sub_pos.mpr (hx.2.trans_lt hp')
    have h₂ := sub_pos.mpr hp'
    apply ContinuousAt.continuousWithinAt
    unfold f baseValue lastValue
    fun_prop (disch:=positivity)
  have h0 : (0:ℝ) ∈ Icc (f y) (f ρ) :=
    ⟨sub_nonpos.mpr h,sub_nonneg.mpr (balanced_top hp hp' ha hs)⟩
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc hle cont h0
  exact ⟨z,hy.trans_le hz.1,hz.2,sub_eq_zero.mp hf⟩

theorem balanced_energy (hp : 0 < ρ) (ha : 0 ≤ a)
    (hz : 0 < z) (h : baseValue ρ a s z=lastValue ρ z) :
    supportValue ρ a s z = rel ρ z + penalty a s z := by
  rw [supportValue,min_eq_right h.ge]
  have eq : s*z*a/(z+a) = s*z-s*z*(z/(z+a)) := by field_simp; ring
  rw [baseValue,tilt_log hz ha hp,lastValue] at h
  rw [eq,rel,penalty,tiltBase,lastValue]
  linear_combination -z*h

end
end Planar.Entropy
#print axioms Planar.Entropy.exists_balanced
