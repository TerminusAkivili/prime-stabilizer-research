import GeoAngle
import GeoLayout
import GeoSystem
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open RankTransfer
variable {Ω : Type}

theorem targets (u : Corner) (F Q : Type) [Fintype F] [Fintype Q]
    [Nonempty F] [Nonempty Q] (m : ℕ) :
    Labels (places u) (wire Q (Data F m) ∘ pairing Q F m) (wireLog F Q m) := by
  have k (x y : Point) (e : dist2 x y = 2*1) : x ≠ y := by
    rintro rfl
    rw [dist_self] at e
    norm_num at e
  have a := k _ _ (oppositeA u zero_lt_one)
  have b := k _ _ (oppositeB u zero_lt_one)
  have h := (pair_label (Q × (Fin m → F)) _ _ a).prod (pair_label (Fin m → F) _ _ b)
  rw [oppositeA u zero_lt_one,oppositeB u zero_lt_one,mul_one,← mul_add,← wireLog_eq F Q m] at h
  rw [pairing_wire]
  exact h

theorem correlation [Nonempty Ω] {S : Ω → Ordinary} (H : AngleLaw S) :
    WireCorrelation (rectangles (systems S)) := by
  intro F Q _ _ _ _ m x T r h
  have b := bound_angle (S:=S) (g:=T ∘ pairing Q F m) (r:=r) H (targets x F Q m)
    (wireLog_pos F Q m) (by rw [places_width];exact x.width_pos)
  rw [same_bracket,same_mass,same_mass] at b
  apply b
  intro i
  rw [pairing_val,places_width]
  have l : ((S i).atlas.chart x 1).val (pack T) ≤ r * exp (wireLog F Q m / x.wid) := h i
  rwa [(S i).atlas_val x zero_lt_one,one_mul] at l

end
end Planar.Geometry
#print axioms Planar.Geometry.targets
#print axioms Planar.Geometry.correlation
