import GeoFee
import GeoDiagonal
import GeoTriMap
import GeoQuad
import GeoSum
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary)

theorem triangleSum {a b : Point} {u : Corner} {η : ℝ} (e : 0 < η)
    (H : frame u η a b) {I X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (s : Finset I) (T : I → Tri X Y Z) :
    S.val (trio a b 0) (∑ i ∈ s, T i) ^ (1/(η*(1+u.x))) ≤
      ∑ i ∈ s, S.val (trio a b 0) (T i) ^ (1/(η*(1+u.x))) := by
  apply S.sum
  · simpa only [trio,duo,sites,singleton_union] using H.width
  · exact mul_pos e (add_pos zero_lt_one u.hx)

def triangle (u : Corner) (η : ℝ) (e : 0 < η) (a b : Point) (H : frame u η a b) :
    ThreeChart u where
  val f := S.val (trio a b 0) f ^ (1/(η*(1+u.x)))
  pos _ := rpow_nonneg (S.nonneg _ _) _
  sum s T := S.triangleSum e H s T
  tensor T V := by rw [S.tensor3,mul_rpow (S.nonneg _ _) (S.nonneg _ _)]
  pull T l m n f g h := rpow_le_rpow (S.nonneg _ _) (S.rows3 a b 0 T l m n f g h)
    (one_div_nonneg.mpr (mul_pos e (add_pos zero_lt_one u.hx)).le)
  transform l m n f g h := rpow_le_rpow (S.nonneg _ _) (S.triMap a b 0 l m n f g h)
    (one_div_nonneg.mpr (mul_pos e (add_pos zero_lt_one u.hx)).le)
  diagonal := by
    intro I X Y Z _ _ _ _ _ f g h P Q R hf hg hh
    obtain ⟨p,q,r,hp,hq,hr,k⟩ := choose_locations H e P Q R (dim I) (log_natCast_nonneg _)
    unfold Corner.charge
    rw [scaleLe e (add_pos zero_lt_one u.hx) (S.nonneg _ _)]
    refine (S.diagonal_spread a b 0 p q r f g h
      (fun h => hf (mt hp h)) (fun h => hg (mt hq h)) (fun h => hh (mt hr h))).trans ?_
    rw [S.triple]
    exact exp_le_exp.mpr k

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.triangle
