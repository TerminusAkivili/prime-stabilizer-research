import GeoSpokes
import GeoRows
import PlanarAtlas
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary)

def rectangle (u : Corner) (η : ℝ) (he : 0 < η) : FourChart u where
  val T := (S.val (rect u η) (flatten T)) ^ (1/(η*u.wid))
  pos T := rpow_nonneg (S.nonneg _ _) _
  wires X Y := by
    intro _ _ _ _
    unfold rect flatten
    rw [S.straight,oppositeA u he,oppositeB u he]
    rw [← scaleExp he u.width_pos (2*(dim X+dim Y))]
    congr 2
    ring
  reverse X := by
    intro _ _
    unfold rect flatten
    rw [S.crossed,second_column u he,column u he]
    rw [← scaleExp he u.width_pos (4*u.y*dim X)]
    congr 2
    ring
  center T := (scaleLe he u.width_pos (S.nonneg _ _)).mpr (S.center _ _ he)
  subtract T V := S.sub _ (flatten T) (flatten V) (rect_width u he) (mul_pos he u.width_pos)
  sum s T := by
    rw [flatten_sum]
    exact S.sum _ _ _ (rect_width u he) (mul_pos he u.width_pos)
  tensor T V := by
    unfold rect
    rw [S.tensor4,mul_rpow (S.nonneg _ _) (S.nonneg _ _)]
  family T := by
    unfold rect
    rw [S.all4,finset_prod_rpow _ _ (fun _ _ => S.nonneg _ _)]
  pull T l m n o f g h i :=
    rpow_le_rpow (S.nonneg _ _) (S.rows _ _ _ _ T l m n o f g h i)
      (one_div_nonneg.mpr (mul_pos he u.width_pos).le)

/-- The interface to the earlier proof asks for charts at every real
number, then queries them only at positive scales. -/
def size (η : ℝ) := if 0 < η then η else 1
theorem size_pos (η : ℝ) : 0 < size η := by
  unfold size
  split <;> first | assumption | exact zero_lt_one
theorem size_eq {η : ℝ} (h : 0 < η) : size η = η := if_pos h

def atlas : Atlas where
  chart u η := S.rectangle u (size η) (size_pos η)
  relay T x u η a he _ hb := by
    simp only [rectangle,size_eq he,size_eq zero_lt_one] at hb ⊢
    rw [scaleLe he u.width_pos (S.nonneg _ _)] at hb
    rw [scaleLe zero_lt_one x.width_pos (S.nonneg _ _),one_mul,← Corner.euclidean,exp_add]
    exact (S.move _ _ _ _).trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)

theorem atlas_val {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (u : Corner) {η : ℝ} (he : 0 < η) (T : Four X Y Z U) :
    (S.atlas.chart u η).val T = S.val (rect u η) (flatten T) ^ (1/(η*u.wid)) := by
  simp only [atlas,rectangle,size_eq he]

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.rectangle
#print axioms Planar.Geometry.Ordinary.atlas
