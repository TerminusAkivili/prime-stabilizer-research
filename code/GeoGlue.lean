import GeoSpokes
import GeoQuad
import PlanarPair
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
namespace Ordinary
variable (S : Ordinary) {X Y Z U I : Type} [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype U] [Fintype I]

theorem glue (a b c d : Point) (f : Tri X Y I) (g : Tri Z U I) :
    S.val (quad a b c d) (flatten (close3 f g)) ≤
      S.val (trio a b 0) f * S.val (trio c d 0) g := by
  let P : Board ((X × Y × I) × Z × U × I) := (trio a b 0).join (trio c d 0)
  let Q : Board (X × Y × Z × U) := quad a b c d
  have ha : (node 0).Follows P (fun x => x.1.2.2) := fun _ _ _ h => h.1.2.2
  have hb : (node 0).Follows P (fun x => x.2.2.2) := fun _ _ _ h => h.2.2.2
  have hc : Q.Follows P (fun x => (x.1.1,x.1.2.1,x.2.1,x.2.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.1.2.1,h.2.1,h.2.2.1⟩
  have hd : Q.Follows Q id := fun _ _ _ h => h
  rw [← S.tensor]
  refine le_trans (le_of_eq ?_) (S.restrict P Q _ _ ((Local.close ha hb).mul
    (Local.matching hc hd)))
  congr 1
  funext ⟨x,y,z,w⟩
  simp [flatten,close3,Fintype.sum_prod_type,external,ite_and,ite_mul,mul_ite]

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.glue
