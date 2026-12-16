/- The heavy-sector contradiction, with uniform errors made explicit.
   All masses on sections are unnormalized. No lower bound for the
   probability of a single chosen record is used. -/
import HeavySector
open Finset
namespace Sector
noncomputable section
variable {I : Type} [Fintype I]

/-- Observation of one line in the sector space. The two distinguished
    entries of a flat supported distribution must agree when positive. -/
def lineTest (x y δ : ℝ) :=
  ∃ u v : ℝ, |x-u| ≤ δ/4 ∧ |y-v| ≤ δ/4 ∧ (0 < u → 0 < v → u = v)

theorem small_light {a d x y : ℝ} (hx : 2*a ≤ x) (hy : y < a) (L : lineTest x y (a*d)) :
    y ≤ a*d := by
  obtain ⟨u,v,h1,h2,flat⟩ := L
  rw [abs_le] at h1 h2
  by_contra! bad
  have vpos : 0 < v := by nlinarith [h2.2]
  have upos : 0 < u := by nlinarith [h1.2]
  nlinarith [flat upos vpos,h1.2,h2.1]

/-- The output of a two- or three-copy section with very low cost is
    tested against a uniform distribution on an affine subset. -/
def planeTest (w q h d : ℝ) :=
  ∃ (T : Type) (_ : Nonempty T) (R : T → ℝ) (s : ℝ),
    (∀ t, |w-q*R t| ≤ d*q/8) ∧ |h-q*s| ≤ d*q/8 ∧ ((∀ t, 0 < R t) → ∀ t, R t=s)

theorem large_atom (P : I → ℝ) (x : I) (h : ∀ i, 0 ≤ P i)
    (tot : ∑ i, P i = 1) (a d : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 < d)
    (hx : 2*a ≤ P x) (L : Finset I)
    (light : ∀ i ∈ L, P i < a) (heavy : ∀ i ∉ L, a ≤ P i)
    (lines : ∀ i ∈ L, lineTest (P x) (P i) (a*d))
    (τ : I → I) (inj : Function.Injective τ)
    (w q special cost : I → ℝ)
    (gen : ∀ i ∈ retain L τ, a^2*P i ≤ w i ∧ w i ≤ q i ∧
      0 ≤ special i ∧ special i ≤ P (τ i)^2 ∧ 0 ≤ cost i)
    (law : ∑ i ∈ retain L τ, q i ≤ 1)
    (cheap : (∑ i ∈ retain L τ, q i * cost i) ≤ d^2)
    (planes : ∀ i ∈ retain L τ, cost i < d → planeTest (w i) (q i) (special i) d) :
    a^2 * ∑ i ∈ L, P i < 6*d := by
  have tiny (i) (hi : i ∈ L) :=
    small_light hx (light i hi) (lines i hi)
  obtain ⟨lim,sp⟩ := tails P τ inj h tot L a (a*d) ha (by positivity) tiny heavy
  rw [mul_div_cancel_left₀ _ ha.ne'] at lim
  have sm : ∑ i ∈ retain L τ, special i ≤ d :=
    (sum_le_sum (fun i hi => (gen i hi).2.2.2.1)).trans (sp.trans (by nlinarith))
  have v (i) (hi : i ∈ retain L τ) : 0 ≤ w i ∧ w i ≤ q i ∧
      0 ≤ special i ∧ 0 ≤ cost i := by
    obtain ⟨a1,a2,a3,_,a5⟩ := gen i hi
    exact ⟨(mul_nonneg (sq_nonneg _) (h i)).trans a1,a2,a3,a5⟩
  by_contra! bad
  have m : 5*d ≤ ∑ i ∈ retain L τ, w i := by
    have b := sum_le_sum (fun i hi => (gen i hi).1)
    rw [← mul_sum] at b
    have d1 : a^2*d ≤ d := mul_le_of_le_one_left hd.le (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left lim (sq_nonneg a)]
  obtain ⟨i,hi,hw,hs,hc⟩ := select_record _ _ _ _ _ d hd v m law sm cheap
  obtain ⟨T,ne,R,s,r1,r2,flat⟩ := planes i hi hc
  exact no_flat_approximation d _ _ _ hd ((v i hi).1.trans (v i hi).2.1)
    hw hs R s r1 r2 flat

end
end Sector
#print axioms Sector.large_atom

