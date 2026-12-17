import SynthMultiply
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}

variable {a c : X → Y} {b : Y → Z}

def AddTo (s : Bench p) (a : X → Y) :=
  Move s (fun t : Y×X => (t.1+a t.2,t.2))

theorem Move.assoc (s : Bench p) (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] :
    Move s (fun t : (X×Y)×Z => (t.1.1,t.1.2,t.2)) :=
  (Move.linear s (AddEquiv.prodAssoc : (X×Y)×Z ≃+ X×Y×Z)).replace (fun _ => rfl)

theorem Move.unassoc (s : Bench p) (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] :
    Move s (fun t : X×Y×Z => ((t.1,t.2.1),t.2.2)) :=
  (Move.linear s (AddEquiv.prodAssoc : (X×Y)×Z ≃+ X×Y×Z).symm).replace (fun _ => rfl)

theorem Move.switch (s : Bench p) (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Fintype X] [Fintype Y] [Fintype Z] :
    Move s (fun t : X×Y×Z => (t.2.1,t.1,t.2.2)) :=
  ((((Move.unassoc s X Y Z).seq ((Move.swap s X Y).side Z)).seq
    (Move.assoc s Y X Z))).replace (fun _ => rfl)

theorem AddTo.hom (s : Bench p) (u : X →+ Y) : AddTo s (fun x => u x) := by
  let e : Y×X ≃+ Y×X := {
    toFun t := (t.1+u t.2,t.2)
    invFun t := (t.1-u t.2,t.2)
    left_inv t := by simp
    right_inv t := by simp
    map_add' t r := Prod.ext (by simp;abel) rfl }
  exact (Move.linear s e).replace (fun _ => rfl)

theorem AddTo.const (s : Bench p) (X : Type) [AddCommGroup X] [Fintype X]
    (d : Y) : AddTo s (fun _ : X => d) :=
  (Move.translate s (d,(0:X))).replace (fun _ => Prod.ext rfl (add_zero _))

theorem AddTo.add (h : AddTo s a) (k : AddTo s c) : AddTo s (fun x => a x+c x) :=
  (Move.seq h k).replace (fun _ => Prod.ext (add_assoc _ _ _) rfl)

theorem AddTo.neg (h : AddTo s a) : AddTo s (fun x => -a x) := by
  have u := (Move.linear s (AddEquiv.neg Y)).side X
  exact ((u.seq h).seq u).replace (fun x => Prod.ext (by simp [add_comm]) rfl)

theorem AddTo.pair {d : X → Z} (h : AddTo s a) (k : AddTo s d) :
    AddTo s (fun x => (a x,d x)) := by
  have q := (Move.assoc s Y Z X).seq (Move.right k Y)
  exact ((((q.seq (Move.switch s Y Z X)).seq (Move.right h Z)).seq
    (Move.switch s Z Y X)).seq (Move.unassoc s Y Z X)).replace (fun _ => rfl)

theorem AddTo.eval (h : AddTo s a) (e : Elementary p Y) :
    Move s (fun x => (a x,x)) := by
  have u := ((Move.store s X e).seq (Move.swap s X Y)).seq h
  exact u.replace fun x => Prod.ext (zero_add _) rfl

theorem AddTo.comp (h : AddTo s a) (k : AddTo s b) (e : Elementary p Y) :
    AddTo s (fun x => b (a x)) := by
  have q := (((h.eval e).right Z).seq (Move.unassoc s Z Y X)).seq (Move.side k X)
  have u := ((q.seq (Move.assoc s Z Y X)).seq (Move.right h.neg Z)).seq
    ((Move.swap s Y X).right Z)
  exact (u.seq (Move.unassoc s Z X Y)).clear fun t => Prod.ext rfl (add_neg_cancel _)

end
end Synthesis
#print axioms Synthesis.AddTo.comp
#print axioms Synthesis.AddTo.pair
#print axioms Synthesis.AddTo.neg
