/- Finite version of the selection argument in the large-sector lemma.
   The map τ is the midpoint map for odd p and the identity for p=2. -/
import Yields
open Finset
namespace Sector
noncomputable section
variable {I : Type} [Fintype I]

def retain (L : Finset I) (τ : I → I) := by
  classical
  exact L.filter (fun i => τ i ∈ L)

theorem tails (P : I → ℝ) (τ : I → I) (inj : Function.Injective τ)
    (h : ∀ i, 0 ≤ P i) (tot : ∑ i, P i = 1) (L : Finset I) (a δ : ℝ)
    (ha : 0 < a) (hd : 0 ≤ δ)
    (light : ∀ i ∈ L, P i ≤ δ) (heavy : ∀ i ∉ L, a ≤ P i) :
    (∑ i ∈ L, P i) ≤ (∑ i ∈ retain L τ, P i) + δ/a ∧
    (∑ i ∈ retain L τ, P (τ i)^2) ≤ δ := by
  classical
  have q (S : Finset I) : (∑ i ∈ S, P (τ i)) ≤ 1 := by
    rw [← sum_image (fun _ _ _ _ e => inj e),← tot]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)
  constructor
  · have m := sum_filter_add_sum_filter_not L (fun i => τ i ∈ L) P
    rw [← m]
    apply add_le_add (le_refl _)
    let D := L.filter (fun i => τ i ∉ L)
    calc
      _ ≤ ∑ i ∈ D, δ/a * P (τ i) := by
        refine sum_le_sum ?_
        intro i hi
        obtain ⟨l,u⟩ := mem_filter.mp hi
        apply (light i l).trans
        have v := mul_le_mul_of_nonneg_left (heavy (τ i) u) (div_nonneg hd ha.le)
        rwa [div_mul_cancel₀ _ ha.ne'] at v
      _ ≤ δ/a := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) (q D)
  · calc
      _ ≤ ∑ i ∈ retain L τ, δ * P (τ i) := by
        apply sum_le_sum
        intro i hi
        rw [sq]
        exact mul_le_mul_of_nonneg_right (light _ (mem_filter.mp hi).2) (h _)
      _ ≤ δ := by rw [← mul_sum]; exact mul_le_of_le_one_right hd (q _)

omit [Fintype I] in
theorem select_record (S : Finset I) (w q h cost : I → ℝ)
    (d : ℝ) (hd : 0 < d)
    (p : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ q i ∧ 0 ≤ h i ∧ 0 ≤ cost i)
    (mass : 5*d ≤ ∑ i ∈ S, w i) (law : ∑ i ∈ S, q i ≤ 1)
    (tiny : ∑ i ∈ S, h i ≤ d)
    (cheap : (∑ i ∈ S, q i * cost i) ≤ d^2) :
    ∃ i ∈ S, d*q i < w i ∧ 2*h i < w i ∧ cost i < d := by
  by_contra! fail
  have step (i) (hi : i ∈ S) :
      w i ≤ d*q i + 2*h i + d⁻¹*(q i*cost i) := by
    obtain ⟨w0,le,h0,c0⟩ := p i hi
    have q0 := w0.trans le
    have v : 0 ≤ d⁻¹*(q i*cost i) := by positivity
    by_cases a : d*q i < w i
    · by_cases b : 2*h i < w i
      · have h1 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (fail i hi a b) q0) (inv_nonneg.mpr hd.le)
        rw [mul_comm (q i) d,inv_mul_cancel_left₀ hd.ne'] at h1
        nlinarith
      · nlinarith
    · linarith
  have H := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at H
  have e : d⁻¹*(∑ i ∈ S, q i * cost i) ≤ d := by
    rw [inv_mul_le_iff₀ hd]
    simpa [sq] using cheap
  nlinarith

/-- Every generating tuple has mass w/q. If the comparison distribution
    is flat on an affine set, a supported tuple forces the special one
    whenever all the generators are supported. No division by q needed. -/
theorem no_flat_approximation {T : Type} [Nonempty T] (d q w h : ℝ)
    (hd : 0 < d) (hq : 0 ≤ q) (hw : d*q < w) (hh : 2*h < w)
    (R : T → ℝ) (s : ℝ)
    (approx : ∀ t, |w - q*R t| ≤ d*q/8) (eq : |h-q*s| ≤ d*q/8)
    (flat : (∀ t, 0 < R t) → ∀ t, R t = s) : False := by
  have pos (t) : 0 < R t := by
    by_contra! h'
    linarith [(abs_le.mp (approx t)).2,mul_nonpos_of_nonneg_of_nonpos hq h',mul_nonneg hd.le hq]
  obtain ⟨t⟩ := ‹Nonempty T›
  have v := approx t
  rw [flat pos t] at v
  linarith [(abs_le.mp v).2,(abs_le.mp eq).1,mul_nonneg hd.le hq]

end
end Sector

