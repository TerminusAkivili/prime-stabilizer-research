import GeoContraction
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
namespace Ordinary
variable (S : Ordinary)

theorem bundle (P Q : Board X) (R T : Board Y) :
    S.val ((P.join R).join (Q.join T)) (link (X × Y)) =
    S.val (P.join Q) (link X) * S.val (R.join T) (link Y) := by
  let u (x : (X × Y) × X × Y) := ((x.1.1,x.2.1),x.1.2,x.2.2)
  let v (x : (X × X) × Y × Y) := ((x.1.1,x.2.1),x.1.2,x.2.2)
  have f : ((P.join Q).join (R.join T)).Follows ((P.join R).join (Q.join T)) u :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  have g : ((P.join R).join (Q.join T)).Follows ((P.join Q).join (R.join T)) v :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
  have e : link (X × Y) = fun x => external (link X) (link Y) (u x) := by
    funext ⟨⟨x,y⟩,x',y'⟩
    by_cases h : x=x' <;> simp [external,link,u,h]
  rw [e,S.relabel _ f g (fun _ => rfl),S.tensor]

variable [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty U]

theorem nodeWire (a b : Point) (I : Type) [Fintype I] [Nonempty I] :
    S.val ((node a).join (node b)) (link I) = exp (dist2 a b * dim I) :=
  S.wire _ _ _

theorem lineCost (a b c d p q r s : Point) (l : ℝ)
    (ha : dist2 a p = l) (hb : dist2 b q = l)
    (hc : dist2 c r = l) (hd : dist2 d s = l) :
    S.val ((quad a b c d).join (quad p q r s)) (link (X × Y × Z × U)) =
    exp ((dim X + dim Y + dim Z + dim U)*l) := by
  simp only [quad,trio,duo,S.bundle,S.nodeWire,ha,hb,hc,hd,← exp_add]
  congr 1
  ring

theorem straight (a b c d : Point) (X Y : Type) [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] :
    S.val (quad a b c d) (fun x => direct X Y x.1 x.2.1 x.2.2.1 x.2.2.2) =
    exp (dist2 a c * dim X + dist2 b d * dim Y) := by
  let u (x : X × Y × X × Y) := ((x.1,x.2.1),x.2.2)
  let v (x : (X × Y) × X × Y) := (x.1.1,x.1.2,x.2)
  have f : ((duo a b).join (duo c d)).Follows (quad a b c d) u :=
    fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have g : (quad a b c d).Follows ((duo a b).join (duo c d)) v :=
    fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩
  have h := S.relabel (link (X × Y)) f g (fun _ => rfl)
  simp only [duo,S.bundle,S.nodeWire,← exp_add] at h
  rw [← h]
  congr 1
  funext ⟨x,y,z,t⟩
  simp [u,link,direct]

theorem crossed (a b c d : Point) (X : Type) [Fintype X] [Nonempty X] :
    S.val (quad a b c d) (fun x => reverseWire X x.1 x.2.1 x.2.2.1 x.2.2.2) =
    exp (dist2 a d * dim X + dist2 b c * dim X) := by
  let u (x : X × X × X × X) := (x.1,x.2.1,x.2.2.2,x.2.2.1)
  have f : (quad a b d c).Follows (quad a b c d) u :=
    fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  have g : (quad a b c d).Follows (quad a b d c) u :=
    fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  rw [← S.straight a b d c X X]
  exact S.relabel (fun x => direct X X x.1 x.2.1 x.2.2.1 x.2.2.2) f g (fun _ => rfl)

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.lineCost
#print axioms Planar.Geometry.Ordinary.straight
#print axioms Planar.Geometry.Ordinary.crossed
