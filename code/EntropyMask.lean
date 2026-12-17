import PlanarMask
import PlanarTail
import EntropyCurvature
open Real
namespace Planar.Entropy
noncomputable section

def H (s : ℝ) := -s*log s-(1-s)*log (1-s)
def second (s β c : ℝ) := c*(1-β)-H s + β*H (s/β)

variable {s β c t z ρ : ℝ}

theorem gibbs (hz : 0 < z) (hz' : z < 1) (hp : 0 < ρ) (hp' : ρ < 1) :
    0 ≤ rel ρ z := by
  have a := tangent_zero hz.le hp hp
  have b := tangent_zero (sub_pos.mpr hz').le (sub_pos.mpr hp') (sub_pos.mpr hp')
  rw [div_self hp.ne',log_one] at a
  rw [div_self (sub_pos.mpr hp').ne',log_one] at b
  unfold rel
  linarith

theorem cross (hz : 0 < z) (hz' : z < 1) (hp : 0 < ρ) (hp' : ρ < 1) :
    H z ≤ -z*log ρ - (1-z)*log (1-ρ) := by
  have h := gibbs hz hz' hp hp'
  rw [rel,log_div hz.ne' hp.ne',log_div (sub_pos.mpr hz').ne' (sub_pos.mpr hp').ne'] at h
  rw [H]
  linarith

theorem second_upper (hs : 0 < s) (hβ : s < β) (ht : 0 < t) (ht' : t < 1) (c : ℝ) :
    second s β c ≤ c*(1-β)-H s-s*log t-(β-s)*log (1-t) := by
  have hb := hs.trans hβ
  have e := mul_le_mul_of_nonneg_left
    (cross (div_pos hs hb) ((div_lt_one hb).mpr hβ) ht ht') hb.le
  rw [show β*(-(s/β)*log t-(1-s/β)*log (1-t)) =
      -s*log t-(β-s)*log (1-t) by field_simp] at e
  rw [second]
  linarith

theorem mask_slope (hs : 0 < s) (hβ : s < β) (hb : β < 1)
    (hd : 0 < second s β c) : exp (-c) < 1-s := by
  have hh := hβ.trans hb
  have h := second_upper hs hβ hs hh c
  unfold H at h
  have hp : 0 < (1-β)*(c+log (1-s)) := by linarith
  have e := pos_of_mul_pos_right hp (sub_nonneg.mpr hb.le)
  exact (lt_log_iff_exp_lt (sub_pos.mpr hh)).mp (by linarith : -c < log (1-s))

theorem mask_test (hs : 0 < s) (hβ : s < β) (hb : β < 1)
    (hd : 0 < second s β c) : CoverTest s c (second s β c) := by
  let t := exp (-c)
  have ht : 0 < t := exp_pos _
  have hu : t < 1-s := mask_slope hs hβ hb hd
  have hu' : 0 < 1-t := by linarith
  have hs' : 0 < 1-s := by linarith
  let q := s*t/((1-s)*(1-t))
  have lt : q<1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine Or.inr ⟨q,by unfold q; positivity,lt,?_⟩
  have eq : q+(1-q)*exp (-c) = t/(1-s) := by
    change q+(1-q)*t=t/(1-s)
    unfold q
    field_simp
    ring
  have h := second_upper hs hβ hu' (by linarith : 1-t<1) c
  have logt : log t = -c := log_exp _
  rw [show 1-(1-t)=t by ring,logt,H] at h
  rw [eq,log_div ht.ne' hs'.ne',show log q =
      (log s+log t)-(log (1-s)+log (1-t)) by
        unfold q
        rw [log_div (by positivity) (by positivity),log_mul hs.ne' ht.ne',
          log_mul hs'.ne' hu'.ne'],logt]
  linarith

theorem decay_positive (hp : 0 < ρ) (h : 0 < decay ρ c) : 0 < c := by
  by_contra! hc
  have t := one_le_exp_iff.mpr (neg_nonneg.mpr hc)
  have hh : 1 ≤ ρ*exp (-c)+(1-ρ) := by nlinarith
  exact (not_lt.mpr (neg_nonpos.mpr (log_nonneg hh))) h

theorem gibbs_tilt (hz : 0 < z) (hz' : z < 1) (hp : 0 < ρ) (hp' : ρ < 1) (d : ℝ) :
    decay ρ d ≤ rel ρ z+z*d := by
  let t := ρ*exp (-d)+(1-ρ)
  have h₁ := sub_pos.mpr hp'
  have h₂ := mul_pos hp (exp_pos (-d))
  have ht : 0 < t := add_pos h₂ h₁
  have he : ρ*exp (-d)/t < 1 := (div_lt_one ht).mpr (by unfold t; linarith)
  have r := gibbs hz hz' (div_pos h₂ ht) he
  have e : 1-ρ*exp (-d)/t = (1-ρ)/t := by
    field_simp
    unfold t
    ring
  rw [rel,e,log_div hz.ne' (by positivity),log_div h₂.ne' ht.ne',log_mul hp.ne' (exp_pos _).ne',
    log_exp,log_div (sub_pos.mpr hz').ne' (by positivity),log_div h₁.ne' ht.ne'] at r
  change -log t ≤ _
  rw [rel,log_div hz.ne' hp.ne',log_div (sub_pos.mpr hz').ne' h₁.ne']
  linarith
end
end Planar.Entropy
#print axioms Planar.Entropy.mask_test
#print axioms Planar.Entropy.gibbs_tilt
