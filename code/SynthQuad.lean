import SynthMove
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

def diff {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (q : X → Y) (x y : X) :=
  q x+q y-q (x+y)-q 0

omit [Fintype X] [Fintype Y] in
theorem diff_symm (q : X → Y) (x y : X) : diff q x y=diff q y x := by
  rw [diff,add_comm (q x),add_comm x];rfl

theorem quadratic (s : Bench p) (d : Dual Y) (q : X → Y)
    (e : ∀ x y z,diff q x (y+z)=diff q x y+diff q x z) :
    Gate s (diag (fun x => d (q x))) := by
  let B : X →+ Dual X := {
    toFun x := {
      toFun y := d (diff q x y)
      map_zero_eq_one' := by simp [diff]
      map_add_eq_mul' y z := by rw [e,AddChar.map_add_eq_mul] }
    map_zero' := by
      apply DFunLike.ext;intro y
      change d (diff q 0 y)=1
      simp [diff]
    map_add' x y := by
      apply DFunLike.ext;intro z
      change d (diff q (x+y) z)=d (diff q x z)*d (diff q y z)
      rw [diff_symm,e,AddChar.map_add_eq_mul,diff_symm q z x,diff_symm q z y] }
  let f (x : X) := d (q x)
  have g := diag_gram (d:=f) (fun _ => AddChar.norm_apply _ _)
  have a (v : Label X) : ∃ c : ℂ,c≠0 ∧ ∀ w,shift (shear B v) (diag f w)=c • diag f (shift v w) := by
    refine ⟨d (q v.1-q 0),dne _ _,fun w => ?_⟩
    funext x
    have t : d (diff q v.1 x)*f (x+v.1) = d (q v.1-q 0)*f x := by
      unfold f diff
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,add_comm x v.1]
      congr 1;abel
    change (v.2+B v.1) x*(f (x+v.1)*w (x+v.1))=d (q v.1-q 0)*(f x*(v.2 x*w (x+v.1)))
    rw [AddChar.add_apply]
    change v.2 x*d (diff q v.1 x)*_ = _
    linear_combination v.2 x*w (x+v.1)*t
  exact turn s (⟨unitaryEquiv (diag f) g rfl,shear B,g,a⟩:Clifford X X)

omit [AddCommGroup X] [Fintype X] in
@[simp] theorem diag_point (f : X → ℂ) (x : X) : diag f (point x)=f x • point x := by
  funext y;by_cases e : y=x <;> simp [AbelPauli.diag,point,e]

def third (x : Triple p) := x.1*x.2.1*x.2.2

def adjust (w : Triple p) (x : Triple p) := third x-third (x+w)

theorem correction (s : Bench p) (w : Triple p) :
    Gate s (diag (fun x => ZMod.stdAddChar (adjust w x))) := by
  apply quadratic
  intro x y z
  simp only [diff,adjust,third,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero]
  ring

end
end Synthesis
#print axioms Synthesis.quadratic
#print axioms Synthesis.correction
