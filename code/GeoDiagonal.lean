import GeoLabel
import TriChart
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary) {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]

theorem diagonal_spread (a b c p q r : Point)
    (f : I → X → ℂ) (g : I → Y → ℂ) (h : I → Z → ℂ)
    (ha : p≠a → ∀ i j, f i=f j) (hb : q≠b → ∀ i j, g i=g j)
    (hc : r≠c → ∀ i j, h i=h j) :
    S.val (trio a b c) (spread f g h) ≤ S.val (trio p q r) (shared I) := by
  let P : Board (I × I × I) := trio p q r
  let Q : Board (X × Y × Z) := trio a b c
  have l : P.Local Q (fun x y => f x.1 y.1) := by
    apply Local.atPoint a
    intro x x' y y' u v
    rw [v.1 rfl]
    by_cases e : p=a
    · rw [u.1 e]
    · rw [ha e x.1 x'.1]
  have m : P.Local Q (fun x y => g x.2.1 y.2.1) := by
    apply Local.atPoint b
    intro x x' y y' u v
    rw [v.2.1 rfl]
    by_cases e : q=b
    · rw [u.2.1 e]
    · rw [hb e x.2.1 x'.2.1]
  have n : P.Local Q (fun x y => h x.2.2 y.2.2) := by
    apply Local.atPoint c
    intro x x' y y' u v
    rw [v.2.2 rfl]
    by_cases e : r=c
    · rw [u.2.2 e]
    · rw [hc e x.2.2 x'.2.2]
  refine le_trans (le_of_eq ?_) (S.restrict P Q _ _ ((l.mul m).mul n))
  congr 1
  funext x
  simp [spread,Fintype.sum_prod_type,shared,ite_and]

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.diagonal_spread
