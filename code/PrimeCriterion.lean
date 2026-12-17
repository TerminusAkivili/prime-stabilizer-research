import EntropyJ
import PrimeAnchor
open Real
namespace Planar
noncomputable section
open Entropy
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
    {x u v : Corner} {ell rate r g a s β ρ q c b : ℝ}
local notation "F" => ZMod p

theorem rate_criterion (he : 0 < ell) (hp : 0 < ρ) (hp' : ρ < 1) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hβ : s < β) (hβ' : β < 1) (hr : 0 < r)
    (err : r < exponent ρ a s)
    (cost : q*r+(2*ell+r)*x.loss u/(u.x+u.y) < decay ρ (second s β c))
    (src : (1+v.x)*g < (1-v.x)*r-(2*ell+r)*x.loss v) :
    Criteria x u v ell r g q ρ s (second s β c) a b c (exponent ρ a s) := by
  have h := add_pos u.hx u.hy
  have hd := decay_positive hp (lt_of_le_of_lt (add_nonneg (mul_nonneg hq hr.le)
    (div_nonneg (mul_nonneg (by positivity) (x.loss_nonneg u)) h.le)) cost)
  refine ⟨hp,hp',mask_test hs hβ hβ' hd,error_test hp hp' ha hs.le (hβ.trans hβ'),err,hb,
    he,hr.le,v.horiz,v.hx.le,hq,?_,?_⟩
  · simp only [marginA,Corner.place]
    linarith
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ h] at cost
    simp only [marginB,Corner.place,Corner.wid]
    linarith

/-- Proposition 3.1. The rational test fraction is specified by its
nonnegative numerator and positive denominator (IntegralRate). -/
theorem shear_criterion (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F)≠0) (hn : 0<n) (frac : IntegralRate a) (ha : 0 < a)
    (hs : 0 < s) (hβ : s < β) (hβ' : β < 1) (hr : 0 < r)
    (err : r < exponent (2/p) a s)
    (cost : r+(2*log p+r)*x.loss u/(u.x+u.y) <
      decay (2/p) (second s β (shearSaving u (log p))))
    (src : (1+v.x)*(1+a)*rate*log 2 < (1-v.x)*r-(2*log p+r)*x.loss v) :
    CubicEstimate p n (rate*log 2) := by
  have hp : (2:ℝ)<p := by exact_mod_cast odd_prime odd
  have ht := rate_criterion (x:=x) (u:=u) (v:=v) (g:=(1+a)*(rate*log 2))
    (ell:=log p) (q:=1) (c:=shearSaving u (log p))
    (log_pos (by linarith)) (by positivity) ((div_lt_one (by linarith)).mpr hp)
    zero_le_one ha.le ha.le hs hβ hβ' hr err (by simpa only [one_mul] using cost)
    (by linarith)
  exact shear_estimate S corr graph odd hn ht frac le_rfl

/-- The corresponding residue criterion of Section 4. -/
theorem residue_criterion (corr : WireCorrelation (rectangles S)) (odd : (2:F)≠0) (hn : 0<n)
    (frac : IntegralRate (5*a)) (ha : 1/35 ≤ a)
    (hs : 0 < s) (hβ : s < β) (hβ' : β < 1) (hr : 0 < r)
    (err : r < exponent (coin p) (ResidueProgram.tilt a) s)
    (cost : Design.multiple u*r+(2*log p+r)*x.loss u/(u.x+u.y) <
      decay (coin p) (second s β (swapSaving u (log p))))
    (src : 5*(1+v.x)*(1+a)*rate*log 2 < (1-v.x)*r-(2*log p+r)*x.loss v) :
    CubicEstimate p n (rate*log 2) := by
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have k := Bounds.coin_range hp
  have ht := rate_criterion (x:=x) (u:=u) (v:=v) (g:=(5+5*a)*(rate*log 2))
    (ell:=log p) (q:=Design.multiple u) (c:=swapSaving u (log p))
    (log_pos hp) k.1 k.2.1 (Design.multiple_pos _) (a:=ResidueProgram.tilt a)
    (by unfold ResidueProgram.tilt; linarith) (b:=5*a) (by linarith) hs hβ hβ' hr
    err cost (by linarith)
  exact residue_estimate S corr odd hn ht frac ha le_rfl

end
end Planar
#print axioms Planar.shear_criterion
#print axioms Planar.residue_criterion
