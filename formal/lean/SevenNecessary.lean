/- Join the decoded universal leaf, its weight-column Gram test,
the product projection, the signed character and the sorted core.
The decoder is required to preserve the squared norm on the six input
rays. Projection is the unnormalized sum of the sixteen checks. -/
import SevenProjection
import SevenUniversal
namespace SevenNecessary
open SevenBits SevenFlags SevenOdd SevenAxis SevenCoreReduction SevenProjection
open SevenGame SevenLinear SevenUniversal Complex
noncomputable section

def decodes (h : Labels) (c : Coeff) :=
  ∀ a ∈ axes, ∀ b : Bool,
    (∑ w ∈ Finset.range 128, normSq (projection a b h w)) =
       256 * ∑ j ∈ Finset.range 8, normSq (column (c j) (SevenTensor.seed a b 0) (SevenTensor.seed a b 1))

theorem zeros {a : ℕ} (ha : a ∈ axes) (b : Bool) :
    F (SevenTensor.seed a b 0) (SevenTensor.seed a b 1) = 0 := by
  rw [F_zero]
  simp [axes] at ha
  rcases ha with rfl|rfl|rfl <;> cases b <;> simp [SevenTensor.seed]

theorem kill {h : Labels} {c : Coeff} (u : universal c) (p : preserves c)
    (d : decodes h c) (a : ℕ) (ha : a ∈ axes) (b : Bool) : annihilates a b h := by
  have q := d a ha b
  have e : (∑ j ∈ Finset.range 8,
      normSq (column (c j) (SevenTensor.seed a b 0) (SevenTensor.seed a b 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [annihilate u p _ _ (zeros ha b) _ (Finset.mem_range.mp hj),map_zero]
  rw [e,mul_zero] at q
  have k := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg (projection a b h j))).mp q
  exact fun w hw => normSq_eq_zero.mp (k _ (Finset.mem_range.mpr hw))

theorem projection_to_core {h : Labels} {c : Coeff} {m : M}
    (grp : Group h) (bits : ∀ g ∈ h, g < 32768)
    (u : universal c) (p : preserves c) (d : decodes h c)
    (g : gram (Finset.range 8) c m) {a b : ℂ}
    (hn : (∑ w ∈ Finset.range 8, normSq (column (c w) a b)) ≠ 0) :
    SevenSieve.rankOne m = true ∧
    (∀ w < 8, ∀ x y, column (c w) x y = F x y * (x*c w 1 + y*c w 2)) ∧
    ∃ x z y, selected h x z y ∧
      ∃ s, s.Perm (SevenSites.sites x z y) ∧ coveredSeed s := by
  obtain ⟨a,b⟩ := necessary u p g hn
  exact ⟨a,b,six_axes grp bits (kill u p d)⟩

#print axioms projection_to_core
end
end SevenNecessary
