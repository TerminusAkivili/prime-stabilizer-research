import PlanarScale

/- A supporting line to D(f||ρ)+sf log(1+A/f) at an arbitrary interior
frequency z. Works also for g=0,m. There is no numerical integration or
root finding in the bound. -/
open Real Finset
namespace Planar
noncomputable section

def tiltBase (A f : ℝ) := 1+A/f
def penalty (A s f : ℝ) := s*f*log (tiltBase A f)
def rel (ρ f : ℝ) := f*log (f/ρ)+(1-f)*log ((1-f)/(1-ρ))
def baseValue (ρ A s z : ℝ) :=
  (1-s)*log (z/ρ)+s*(log ((z+A)/ρ) + z/(z+A) - 1)
def lastValue (ρ z : ℝ) := log ((1-z)/(1-ρ))
def supportValue (ρ A s z : ℝ) :=
  min (baseValue ρ A s z) (lastValue ρ z) + s*z*A/(z+A)

theorem shifted_tangent {x z A ρ : ℝ}
    (hx : 0 ≤ x) (hz : 0 < z) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    x*log ((x+A)/ρ) ≥ x*log ((z+A)/ρ) + z/(z+A)*(x-z) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have Z : 0 < z+A := by positivity
  have X : 0 < x+A := by positivity
  have t := Real.log_le_sub_one_of_pos (div_pos Z X)
  rw [Real.log_div Z.ne' X.ne'] at t
  have h1 : z/(z+A)*(x-z) ≤ x*(1-(z+A)/(x+A)) := by
    field_simp
    nlinarith [mul_nonneg hA (sq_nonneg (x-z))]
  rw [Real.log_div X.ne' hρ.ne', Real.log_div Z.ne' hρ.ne']
  linarith [mul_le_mul_of_nonneg_left t hx]

theorem tangent_zero {x z ρ : ℝ}
    (hx : 0 ≤ x) (hz : 0 < z) (hρ : 0 < ρ) :
    x*log (x/ρ) ≥ x*log (z/ρ) + (x-z) := by
  simpa [hz.ne'] using shifted_tangent hx hz le_rfl hρ

theorem energy_tangent {ρ A s z f : ℝ} (hp : 0 < ρ) (hp' : ρ < 1)
    (ha : 0 ≤ A) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hz : 0 < z) (hz' : z < 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    supportValue ρ A s z ≤ rel ρ f + penalty A s f := by
  have t1 := mul_le_mul_of_nonneg_left (tangent_zero hf hz hp) (sub_nonneg.mpr hs')
  have t2 := mul_le_mul_of_nonneg_left (shifted_tangent hf hz ha hp) hs
  have t3 := tangent_zero (sub_nonneg.mpr hf') (sub_pos.mpr hz') (sub_pos.mpr hp')
  have ep : rel ρ f + penalty A s f =
      (1-s)*(f*log (f/ρ)) + s*(f*log ((f+A)/ρ)) + (1-f)*log ((1-f)/(1-ρ)) := by
    rcases hf.eq_or_lt with h|h
    · simp [← h,rel,penalty]
    have et : (f+A)/ρ = f/ρ*tiltBase A f := by unfold tiltBase; field_simp
    have pos : 0 < tiltBase A f := by unfold tiltBase; positivity
    rw [rel,penalty,et,log_mul (by positivity) pos.ne']
    ring
  rw [ep,supportValue]
  have low : min (baseValue ρ A s z) (lastValue ρ z) ≤
      f*baseValue ρ A s z+(1-f)*lastValue ρ z := by
    let w := min (baseValue ρ A s z) (lastValue ρ z)
    have h1 : w ≤ baseValue ρ A s z := min_le_left _ _
    have h2 : w ≤ lastValue ρ z := min_le_right _ _
    change w ≤ _
    linarith [mul_le_mul_of_nonneg_left h1 hf,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hf')]
  unfold baseValue lastValue at low ⊢
  have hpz : 0 < z+A := by positivity
  have j : s*z*A/(z+A) = s*z - s*z*(z/(z+A)) := by field_simp; ring
  rw [j]
  linarith

end
end Planar
#print axioms Planar.energy_tangent

