import GeoPoint
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open ProbabilityTheory
def high (s : Finset Point) (g : Plane2) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun x => dot x g) else 0

/-- ATG (4.3), including the normalization. -/
def width (s : Finset Point) := √(2*π)*(∫ g, high s g ∂stdGaussian Plane2)

def separates (s : Finset Point) : Test := fun g t =>
  if (∃ x ∈ s, above (dot x g) t = true) ∧ (∃ x ∈ s, above (dot x g) t = false)
  then 1 else 0

theorem high_integrable (s : Finset Point) :
    Integrable (high s) (stdGaussian Plane2) := by
  induction s using Finset.induction_on with
  | empty => simp [show high ∅ = (fun _ => 0) by funext; simp [high]]
  | @insert p s hp ih =>
    by_cases h : s.Nonempty
    · have e : high (insert p s) = (⇑(dot p) ⊔ high s) := by
        funext g
        simp [high,h,sup'_insert h]
      rw [e]
      exact (IsGaussian.integrable_dual _ _).sup ih
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      have e : high {p} = dot p := by funext g; simp [high]
      exact e.symm ▸ (IsGaussian.integrable_dual _ _)

theorem high_hit (s : Finset Point) (h : s.Nonempty) (g : Plane2) :
    ∃ p ∈ s, high s g = dot p g := by
  rw [high,dif_pos h]
  exact exists_mem_eq_sup' _ _

theorem high_bound {s : Finset Point} {x : Point} (h : x ∈ s) (g : Plane2) :
    dot x g ≤ high s g := by
  rw [high,dif_pos (show s.Nonempty from ⟨_,h⟩)]
  exact le_sup' (fun x => dot x g) h

theorem span_test (s : Finset Point) (h : s.Nonempty) (g : Plane2) :
    (∫ t, separates s g t) = high s g + high s (-g) := by
  obtain ⟨x,hx,h1⟩ := high_hit s h g
  obtain ⟨y,hy,h2⟩ := high_hit s h (-g)
  rw [map_neg] at h2
  have hm : dot y g ≤ high s g := high_bound hy g
  have e : separates s g = betweenTest (-(high s (-g))) (high s g) := by
    funext t
    have e₁ : (∃ z ∈ s, above (dot z g) t = true) ↔ t < high s g := by
      simp only [above,decide_eq_true_eq]
      exact ⟨fun ⟨_,hz,ht⟩ => lt_of_lt_of_le ht (high_bound hz _),
        fun ht => ⟨x,hx,h1 ▸ ht⟩⟩
    have e₂ : (∃ z ∈ s, above (dot z g) t = false) ↔ -high s (-g) ≤ t := by
      simp only [above,decide_eq_false_iff_not,not_lt]
      constructor
      · rintro ⟨z,hz,ht⟩
        have hv := high_bound hz (-g)
        rw [map_neg] at hv
        linarith
      · intro ht
        exact ⟨y,hy,by linarith⟩
    simp only [separates,e₁,e₂,test_interval (show -high s (-g) ≤ high s g by linarith)]
    simp [Set.indicator, and_comm]
  rw [e,test_integral,abs_of_nonpos (by linarith)]
  ring

theorem width_eq (s : Finset Point) (h : s.Nonempty) :
    width s = gaussian (separates s) := by
  let neg := LinearIsometryEquiv.neg ℝ (E:=Plane2)
  have hm := stdGaussian_map neg
  have hi : Integrable (fun g => high s (-g)) (stdGaussian Plane2) := by
    exact (integrable_map_measure (by rw [hm]; exact (high_integrable s).aestronglyMeasurable)
      neg.continuous.aemeasurable).mp (by rw [hm]; exact high_integrable s)
  have he : (∫ g, high s (-g) ∂stdGaussian Plane2) =
      ∫ g, high s g ∂stdGaussian Plane2 := by
    change (∫ g, high s (neg g) ∂stdGaussian Plane2) = _
    rw [← integral_map (f:=high s) neg.continuous.aemeasurable
      (by rw [hm]; exact (high_integrable s).aestronglyMeasurable),hm]
  simp only [width,gaussian,span_test s h,integral_add (high_integrable s) hi,he,factor]
  ring

end
end Planar.Geometry
#print axioms Planar.Geometry.width_eq
