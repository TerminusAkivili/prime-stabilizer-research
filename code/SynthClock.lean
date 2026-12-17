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

def quarter : Dual (ZMod 4) where
  toFun x := Complex.I^x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have h : 4=orderOf Complex.I := (primitive 2).eq_orderOf
    rw [ZMod.val_add,← pow_add]
    exact (show Complex.I^((x.val+y.val)%4)=Complex.I^(x.val+y.val) by
      generalize x.val+y.val=n;rw [h,pow_mod_orderOf])

theorem bit_phase (s : Bench 2) :
    Gate s (diag (fun x : ZMod 2 => Complex.I^x.val)) := by
  let q (x : ZMod 2) : ZMod 4 := x.val
  have e : ∀ x y z,diff q x (y+z)=diff q x y+diff q x z := by decide +kernel
  have h : (fun x => quarter (q x))=(fun x : ZMod 2 => Complex.I^x.val) := by
    funext x
    change Complex.I^(x.val:ZMod 4).val=_
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_trans x.val_lt (by decide : 2<4))]
  rw [← h]
  exact quadratic s quarter q e

theorem phase_letter (s : Bench p) :
    ∃ d : ZMod p → ℂ,Gate s (diag d) ∧ d 0=1 ∧ d 1=root p := by
  by_cases e : p=2
  · subst p;exact ⟨_,bit_phase s,by simp,by change Complex.I^1=root 2;rw [pow_one,root_I]⟩
  refine ⟨fun x => ZMod.stdAddChar x,?_,by simp,by simp [root,e]⟩
  apply quadratic s (ZMod.stdAddChar (N:=p)) (fun x : ZMod p => x)
  simp [diff]

end
end Synthesis
#print axioms Synthesis.bit_phase
#print axioms Synthesis.phase_letter
