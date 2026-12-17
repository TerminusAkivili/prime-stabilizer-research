import RateExp
open Real
namespace Planar.Bounds
noncomputable section

def arc (t : ℝ) (ht : 0 < t) (hu : t < 1) : Corner where
  x := 2*t/(1+t^2)
  y := (1-t^2)/(1+t^2)
  hx := by positivity
  hy := div_pos (by nlinarith) (by positivity)
  unit := by
    have h : 0 < 1+t^2 := by positivity
    field_simp
    ring

theorem test_lower {ρ A s z lo hi e E a b c : ℝ} (ha : 0 ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 < z) (hz' : z < 1) (pl : 0 < lo) (ph : hi < 1)
    (hl : lo ≤ ρ) (hh : ρ ≤ hi)
    (l₁ : a ≤ log (z/hi)) (l₂ : b ≤ log ((z+A)/hi)) (l₃ : c ≤ log ((1-z)/(1-lo)))
    (h₁ : e ≤ (1-s)*a + s*(b+z/(z+A)-1)) (h₂ : e ≤ c)
    (he : E ≤ e+s*z*A/(z+A)) : ErrorTest ρ A s E := by
  have hp := pl.trans_le hl
  have hu := hp.trans_le hh
  have hp' := hh.trans_lt ph
  refine ⟨ha,hs,hs',z,hz,hz',he.trans (add_le_add_left (le_min ?_ ?_) _)⟩
  · apply h₁.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (l₁.trans (log_le_log (by positivity)
        (div_le_div_of_nonneg_left hz.le hp hh))) (sub_nonneg.mpr hs')
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (add_le_add_left (l₂.trans (log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hp hh))) _) _) hs
  · exact (h₂.trans l₃).trans (log_le_log
      (div_pos (sub_pos.mpr hz') (sub_pos.mpr (hl.trans_lt hp')))
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hz'.le) (sub_pos.mpr hp')
        (sub_le_sub_left hl _)))

theorem cover_bound {s c d q b h : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (hq' : q < 1)
    (hc : exp (-c) ≤ b) (hl : h ≤ log q)
    (he : q + (1-q)*b ≤ exp (-d+s*h)) : CoverTest s c d := by
  refine Or.inr ⟨q,hq,hq',?_⟩
  rw [sub_le_iff_le_add]
  have hp := sub_pos.mpr hq'
  apply (log_le_iff_le_exp (by positivity)).mpr
  exact ((add_le_add_right (mul_le_mul_of_nonneg_left hc hp.le) _).trans he).trans
    (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_left hl hs) _))

theorem decay_bound {lo ρ d D b : ℝ} (hρ : ρ < 1) (hl : 0 < lo) (h : lo ≤ ρ)
    (hb : b ≤ 1) (he : exp (-d) ≤ b) (hu : lo*b+(1-lo) ≤ exp (-D)) : D ≤ decay ρ d := by
  rw [decay,le_neg,log_le_iff_le_exp
    (add_pos (mul_pos (hl.trans_le h) (exp_pos _)) (sub_pos.mpr hρ))]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left he (hl.trans_le h).le] :
    ρ*exp (-d)+(1-ρ) ≤ lo*b+(1-lo)) hu

theorem decreasing {x y b : ℝ} (h : y ≤ x) (e : exp (-y) ≤ b) : exp (-x) ≤ b :=
  (exp_le_exp.mpr (neg_le_neg h)).trans e

theorem saving {u : Corner} {l L c : ℝ} (he : L ≤ l)
    (h : c ≤ 2*(1-u.y)*L/u.wid) : c ≤ shearSaving u l :=
  h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (sub_nonneg.mpr u.vert)))
    u.width_pos.le)

theorem saving' {u : Corner} {l L c : ℝ} (he : L ≤ l)
    (h : c ≤ 4*(1-u.y)*L/u.wid) : c ≤ swapSaving u l :=
  h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (sub_nonneg.mpr u.vert)))
    u.width_pos.le)

theorem bounds {x u v : Corner} {ell r g q D E M : ℝ}
    (he : 0 < ell) (hr : 0 ≤ r) (hq : 0 ≤ q) (hd : E ≤ D)
    (hM : ell ≤ M ∨ (x=u ∧ x=v))
    (ha : 0 < marginA (x.place v) M v.x r g)
    (hb : 0 < marginB (x.place u) M r q E) :
    Strict (x.place u) (x.place v) ell v.x r g q D := by
  refine ⟨he,hr,v.horiz,v.hx.le,hq,?_,?_⟩
  · rcases hM with h|⟨_,rfl⟩
    · unfold marginA at ha ⊢
      nlinarith [mul_le_mul_of_nonneg_right h (x.place v).bound]
    · simpa [marginA,Corner.place] using ha
  · have hd' := mul_le_mul_of_nonneg_left hd (x.place u).positive.le
    rcases hM with h|⟨rfl,_⟩
    · unfold marginB at hb ⊢
      nlinarith [mul_le_mul_of_nonneg_right h (x.place u).bound]
    · simp only [marginB,Corner.place,Corner.same,mul_zero,sub_zero] at hb ⊢
      change x.wid*E ≤ x.wid*D at hd'
      linarith

theorem coin_range {p : ℕ} (hp : 1 < (p:ℝ)) :
    0 < coin p ∧ coin p < 1 ∧ coin p ≤ 1/2 := by
  have hn : (0:ℝ)<p := by linarith
  unfold coin
  exact ⟨div_pos (by nlinarith) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

theorem coin_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : coin a ≤ coin b := by
  have hb := ha.trans_le hab
  unfold coin
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end
end Planar.Bounds
#print axioms Planar.Bounds.bounds
