import SynthQuad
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

def subtract (X : Type) [AddCommGroup X] : X×X ≃+ X×X where
  toFun x := (x.2-x.1,x.1)
  invFun x := (x.2,x.2+x.1)
  left_inv x := Prod.ext rfl (by simp)
  right_inv x := Prod.ext (by simp) rfl
  map_add' x y := Prod.ext (by simp;abel) rfl

def imprint (p : ℕ) [Fact p.Prime] (w : Triple p) :=
  (rows (Y:=Triple p) w).comp (((Clifford.rename (subtract (Triple p))).map.toLinearMap).comp
    (attach (cubicUnit p)))

def recover (p : ℕ) [Fact p.Prime] (w : Triple p) :=
  diag (fun x => ZMod.stdAddChar (adjust w x))

theorem inject_branch (w : Triple p) :
    (recover p w).comp (imprint p w)=normal (Triple p) • diag cubic := by
  apply LinearMap.ext;intro f;funext x
  change ZMod.stdAddChar (adjust w x)*(f x*cubicUnit p (x+w)) =
    normal (Triple p)*(cubic x*f x)
  have t : ZMod.stdAddChar (adjust w x)*cubic (x+w)=cubic x := by
    change ZMod.stdAddChar (third x-third (x+w))*ZMod.stdAddChar (third (x+w))=_
    rw [← AddChar.map_add_eq_mul,sub_add_cancel];rfl
  rw [cubicUnit,Pi.smul_apply,smul_eq_mul]
  linear_combination normal (Triple p)*f x*t

/-- No rejection after the resource state has touched the data. -/
theorem cubic_gate (s : Bench p) : Gate s (diag (cubic (p:=p))) := by
  have t : Net s (fun _ => imprint p) := by
    have q := ((Net.reserve (s:=s) (X:=Triple p)).seq
      (.free (.turn (Clifford.rename (subtract (Triple p)))))).seq (.free .read)
    exact q.rename (Equiv.punitProd _ |>.symm.trans
      ((Equiv.punitProd _).symm.prodCongr (Equiv.refl _)))
  exact Gate.adapt t (T:=recover p) (correction s) (fun _ i => ⟨_,inject_branch i⟩)

end
end Synthesis
#print axioms Synthesis.inject_branch
#print axioms Synthesis.cubic_gate
