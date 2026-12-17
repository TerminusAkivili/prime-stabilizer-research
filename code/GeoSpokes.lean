import GeoWires
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

def rect (u : Corner) (η : ℝ) : Board (X × Y × Z × U) :=
  quad (A u η) (B u η) (-(A u η)) (-(B u η))

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] in
theorem rect_width (u : Corner) {η : ℝ} (e : 0 < η) :
    width (rect (X:=X) (Y:=Y) (Z:=Z) (U:=U) u η).sites = η * u.wid := by
  simpa only [rect,quad,trio,duo,sites,square,singleton_union] using width_rectangle u e

namespace Ordinary
variable (S : Ordinary) (u : Corner) {η : ℝ}

theorem center (f : X × Y × Z × U → ℂ) (e : 0 < η) :
    S.val (rect u η) f ≤ exp (η*(dim X+dim Y+dim Z+dim U)) := by
  rcases isEmpty_or_nonempty (X × Y × Z × U) with h|⟨x,y,z,w⟩
  · rw [show f=0 from Subsingleton.elim _ _,S.zero]
    exact (exp_pos _).le
  letI : Nonempty X := ⟨x⟩
  letI : Nonempty Y := ⟨y⟩
  letI : Nonempty Z := ⟨z⟩
  letI : Nonempty U := ⟨w⟩
  let P : Board (X × Y × Z × U) := quad 0 0 0 0
  have a : (node 0).Follows P id := by
    intro t v w h e'
    exact Prod.ext (h.1 e') (Prod.ext (h.2.1 e') (Prod.ext (h.2.2.1 e') (h.2.2.2 e')))
  have b : S.val P f ≤ 1 := by
    have g := S.pull f _ _ a (.constant 1)
    simp only [id_eq,one_mul] at g
    exact g.trans (S.one_site _ _)
  have dist (x : Point) : dist2 0 (-x) = dist2 x 0 := by
    rw [symmetry,← neg_both,neg_neg,neg_zero]
  have m := S.transfer P (rect u η) f
  unfold P rect at m
  rw [S.lineCost _ _ _ _ _ _ _ _ η
    ((symmetry _ _).trans (centerA u e)) ((symmetry _ _).trans (centerB u e))
    ((dist _).trans (centerA u e)) ((dist _).trans (centerB u e)),mul_comm _ η] at m
  exact m.trans (mul_le_of_le_one_left (exp_pos _).le b)

theorem move [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U]
    (x : Corner) (f : X × Y × Z × U → ℂ) (η : ℝ) :
    S.val (rect x 1) f ≤ S.val (rect u η) f *
      exp ((dim X+dim Y+dim Z+dim U)*Corner.radius x u η) := by
  have a := (symmetry _ _).trans (moveA u x η)
  have b := (symmetry _ _).trans (moveB u x η)
  have h := S.transfer (rect u η) (rect x 1) f
  unfold rect at h
  rw [S.lineCost _ _ _ _ _ _ _ _ _ a b ((neg_both _ _).trans a) ((neg_both _ _).trans b)] at h
  exact h

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.center
#print axioms Planar.Geometry.Ordinary.move
