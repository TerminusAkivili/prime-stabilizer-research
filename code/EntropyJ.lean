import EntropyBalance
open Real
namespace Planar.Entropy
noncomputable section
variable {ρ s a z : ℝ}

theorem penalty_lower (hp : 0 < ρ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hz : 0 < z) (hle : z ≤ ρ) : z*first ρ a s ≤ penalty a s z := by
  rw [first,penalty,tiltBase,← mul_assoc,mul_comm z s]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_left ha hz hle) _))
    (by positivity)

theorem tangent_bound (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hz : 0 < z) (hz' : z < 1) :
    ρ*first ρ a s + slope ρ a s*(z-ρ) + (1-s)*rel ρ z ≤ rel ρ z+penalty a s z := by
  have a₁ := shifted_tangent hz.le hp ha hp
  rw [tilt_log hz ha hp,tilt_log hp ha hp,div_self hp.ne',log_one] at a₁
  have a₂ := tangent_zero (sub_pos.mpr hz').le (sub_pos.mpr hp') (sub_pos.mpr hp')
  rw [div_self (sub_pos.mpr hp').ne',log_one] at a₂
  have eq : s*a/(a+ρ) = s*(1-ρ/(ρ+a)) := by field_simp; ring
  rw [slope,eq,first,rel,penalty,tiltBase]
  linear_combination s*a₁+s*a₂

theorem square_min {v s : ℝ} (hv : 0 < v) (hs : s < 1) (b w : ℝ) :
    -(v*b^2/(2*(1-s))) ≤ b*w+(1-s)*(w^2/(2*v)) := by
  have h := sub_pos.mpr hs
  field_simp
  nlinarith [sq_nonneg (v*b+(1-s)*w)]

theorem energy_lower (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hs' : s < 1) (hz : 0 < z) (hle : z ≤ ρ) :
    exponent ρ a s ≤ rel ρ z+penalty a s z := by
  refine max_le ?_ ?_
  · exact (gibbs_tilt hz (hle.trans_lt hp') hp hp' _).trans
      (add_le_add_right (penalty_lower hp ha hs hz hle) _)
  · have q := mul_le_mul_of_nonneg_left (rel_lower hp hp' hz hle)
      (sub_nonneg.mpr hs'.le)
    have sq := square_min (variance_pos hp) hs' (slope ρ a s) (z-ρ)
    apply le_trans _ (tangent_bound hp hp' ha hs hz (hle.trans_lt hp'))
    linarith

theorem error_test (hp : 0 < ρ) (hp' : ρ < 1) (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s < 1) :
    ErrorTest ρ a s (exponent ρ a s) := by
  obtain ⟨z,hz,hle,he⟩ := exists_balanced hp hp' ha hs hs'
  refine ⟨ha,hs,hs'.le,z,hz,hle.trans_lt hp',?_⟩
  rw [balanced_energy hp ha hz he]
  exact energy_lower hp hp' ha hs hs' hz hle

end
end Planar.Entropy
#print axioms Planar.Entropy.error_test
