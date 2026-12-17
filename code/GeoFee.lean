import GeoPerimeter
import TriChart
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

theorem dist_self (p : Point) : dist2 p p = 0 := by simp [dist2]

theorem choose_locations {a b : Point} {u : Corner} {η : ℝ}
    (H : frame u η a b) (e : 0 < η) (P Q R : Prop) (m : ℝ) (hm : 0 ≤ m) :
    ∃ p q r : Point, (P → p=a) ∧ (Q → q=b) ∧ (R → r=0) ∧
      (dist2 p q + dist2 q r + dist2 r p)/2 * m ≤
      η*(u.x*fee P m + u.x*fee Q m + (1-u.x)*fee R m) := by
  have ab := H.1
  have ba := (symmetry _ _).trans ab
  have a0 := H.2.1
  have b0 := H.2.2
  have x0 := (symmetry _ _).trans a0
  have y0 := (symmetry _ _).trans b0
  have hz : 0 ≤ η*(u.x*m) := mul_nonneg e.le (mul_nonneg u.hx.le hm)
  have ht : 0 ≤ η*((1-u.x)*m) := mul_nonneg e.le (mul_nonneg (sub_nonneg.mpr u.horiz) hm)
  by_cases hp : P
  · by_cases hq : Q
    · by_cases hr : R
      · exact ⟨a,b,0,by simp [fee,hp,hq,hr,ab,b0,x0]; linarith⟩
      · exact ⟨a,b,a,by simp [fee,hp,hq,hr,ab,ba,dist_self]; linarith⟩
    · by_cases hr : R
      · exact ⟨a,a,0,by simp [fee,hp,hq,hr,a0,x0,dist_self]; linarith⟩
      · exact ⟨a,a,a,by simpa [fee,hp,hq,hr,dist_self] using hz⟩
  · by_cases hq : Q
    · by_cases hr : R
      · exact ⟨b,b,0,by simp [fee,hp,hq,hr,b0,y0,dist_self]; linarith⟩
      · exact ⟨b,b,b,by simpa [fee,hp,hq,hr,dist_self] using hz⟩
    · by_cases hr : R
      · exact ⟨0,0,0,by simpa [fee,hp,hq,hr,dist_self] using ht⟩
      · exact ⟨0,0,0,by simp [fee,hp,hq,hr,dist_self]⟩

end
end Planar.Geometry
#print axioms Planar.Geometry.choose_locations
