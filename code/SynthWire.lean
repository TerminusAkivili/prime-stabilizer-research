import SynthRaw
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

theorem wire_eq (a : X ≃+ Y) : push a=(Clifford.rename a).map.toLinearMap := by
  symm;apply push_map;intro j;funext y
  change point j (a.symm y)=point (a j) y
  simp [point,a.symm_apply_eq]

theorem wire_apply (a : X ≃+ Y) (f : X → ℂ) (y : Y) : push a f y=f (a.symm y) := by
  rw [wire_eq];rfl

theorem wire_swap (v : X → ℂ) (w : Y → ℂ) :
    push (AddEquiv.prodComm : X×Y ≃+ Y×X) (pair v w)=pair w v :=
  funext fun _ => (wire_apply _ _ _).trans (mul_comm _ _)

theorem wire_assoc (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    push (AddEquiv.prodAssoc : (X×Y)×Z ≃+ X×Y×Z) (pair (pair u v) w)=pair u (pair v w) :=
  funext fun _ => (wire_apply _ _ _).trans (mul_assoc _ _ _)

theorem wire_unassoc (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    push (AddEquiv.prodAssoc : (X×Y)×Z ≃+ X×Y×Z).symm (pair u (pair v w))=pair (pair u v) w :=
  funext fun _ => (wire_apply _ _ _).trans (mul_assoc _ _ _).symm

def flipTail (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] :
    (X×Y)×Z ≃+ (X×Z)×Y where
  toFun t := ((t.1.1,t.2),t.1.2)
  invFun t := ((t.1.1,t.2),t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem wire_flip (u : X → ℂ) (v : Y → ℂ) (w : Z → ℂ) :
    push (flipTail X Y Z) (pair (pair u v) w)=pair (pair u w) v := by
  funext ⟨⟨x,z⟩,y⟩;rw [wire_apply]
  change u x*v y*w z=u x*w z*v y;ring

def secondOp (X : Type) [AddCommGroup X] [Fintype X] (B : Op Y Z) : Op (X×Y) (X×Z) :=
  (push (AddEquiv.prodComm : Z×X ≃+ X×Z)).comp
    ((extendOp B).comp (push (AddEquiv.prodComm : X×Y ≃+ Y×X)))

theorem Raw.other (h : Raw s G) (X : Type) [AddCommGroup X] [Fintype X] :
    Raw s (fun θ i => secondOp X (G θ i)) :=
  by
    have k := (Raw.side (Z:=X) h).before (Direct.wire s (AddEquiv.prodComm : X×Y ≃+ Y×X))
    have r := k.after (Direct.wire s (AddEquiv.prodComm : Z×X ≃+ X×Z))
    exact r.rewrite (fun _ _ _ => rfl)

theorem second_pair (B : Op Y Z) (u : X → ℂ) (v : Y → ℂ) :
    secondOp X B (pair u v)=pair u (B v) := by
  rw [secondOp,LinearMap.comp_apply,LinearMap.comp_apply,wire_swap,extend_pair,wire_swap]

end
end Synthesis
#print axioms Synthesis.Raw.other
#print axioms Synthesis.second_pair
