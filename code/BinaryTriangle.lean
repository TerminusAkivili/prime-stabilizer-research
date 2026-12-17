import BinaryPorts
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar Real
variable {u : Planar.Corner} {T : Tri X Y Z}

variable [Module (ZMod 2) X] [Module (ZMod 2) Y] [Module (ZMod 2) Z]

theorem signal_cost (P : ThreeChart u) (T : Tri X Y Z) :
    P.val (doubled T) ≤
      exp (u.charge (dim X) (dim Y) (dim Z))*exp (u.charge (dim X) (dim Y) (dim Z)) := by
  letI : Module B (Label X) := AddCommGroup.zmodModule label_two
  letI : Module B (Label Y) := AddCommGroup.zmodModule label_two
  letI : Module B (Label Z) := AddCommGroup.zmodModule label_two
  letI : Module B (modes T) := AddCommGroup.zmodModule (fun t => Subtype.ext (label_two t.val))
  rw [expansion,← exp_add,Corner.charge_add]
  apply (P.transform (px T) (py T) (pz T) entry entry entry).trans
  have h := Codes.upper P ((px T).toZModLinearMap 2) ((py T).toZModLinearMap 2)
    ((pz T).toZModLinearMap 2)
  rw [label_dim,label_dim,label_dim] at h
  exact h

def shear3 (v : (X×X)×X) := ((v.1.1-v.2,v.1.2-v.2),v.1.1+v.1.2-v.2)

theorem cube_cost (P : ThreeChart u) (h : Ray T) :
    P.val T*P.val T*P.val T≤P.val (doubled T)*P.val T := by
  obtain ⟨q,r,e⟩ := triple_representation h
  rw [← P.tensor,← P.tensor,← P.tensor]
  apply le_trans _ (P.pull _ shear3 shear3 shear3
    (fun x => r*q (x.2,0,0)) (fun y => q (0,y.2,0)) (fun z => q (0,0,z.2)))
  apply le_of_eq
  congr 1
  funext ⟨x,y,z⟩
  simp only [times3,picked]
  rw [e,pieces q]
  simp only [mul_assoc]
  rfl

/-- Characteristics two and odd require different changes of variables.
Here three copies give a code and one copy of the original state. -/
theorem triangle (P : ThreeChart u) (h : T∈dict (X×Y×Z)) :
    P.val T≤exp (u.charge (dim X) (dim Y) (dim Z)) := by
  rcases h with rfl|h
  · rw [P.zero];exact (exp_pos _).le
  have a := P.pos T
  have b := cube_cost P h
  have c := signal_cost P T
  rcases a.eq_or_lt with e|e
  · rw [← e];exact (exp_pos _).le
  have k := (le_of_mul_le_mul_right b e).trans c
  exact le_of_sq_le_sq (by simpa [sq] using k) (exp_pos _).le

end
end Binary
#print axioms Binary.signal_cost
#print axioms Binary.cube_cost
#print axioms Binary.triangle
