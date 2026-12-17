import HepTriple

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}
open SevenSieve (comm span extend mul xspan signs cores sixCore)
open SevenSection (unsigned)

open SevenAction (power)
open Complex (I)

theorem pair_power (w : ℕ) (h : w<128) :
    power 16480 (w ^^^ sh 16480)%4=2 ∧
      (power 28672 w%4=2 ∧ power 28672 (w ^^^ sh 16480)%4=2 ∨
       power 28672 w%4=0 ∧ power 28672 (w ^^^ sh 16480)%4=0 ∧
       wt w=wt (w ^^^ sh 16480)) := by
  have d : ∀ i : Fin 128,power 16480 (i.val ^^^ sh 16480)%4=2 ∧
      (power 28672 i.val%4=2 ∧ power 28672 (i.val ^^^ sh 16480)%4=2 ∨
       power 28672 i.val%4=0 ∧ power 28672 (i.val ^^^ sh 16480)%4=0 ∧
       wt i.val=wt (i.val ^^^ sh 16480)) := by decide +kernel
  exact d ⟨_,h⟩

theorem two_cancel (x y : ℂ) :
    let f := input x y
    obs 16480 (f+obs 28672 f)=-(f+obs 28672 f) := by
  dsimp only
  funext i
  obtain ⟨w,h,rfl⟩ := onto i
  have z (a) : obs 28672 (input x y) (bin 7 a)=
      I^(power 28672 a%4)*input x y (bin 7 a) := by
    rw [obs_dst,show sh 28672=0 from rfl,Nat.xor_zero,← SevenAction.fourth]
    rfl
  obtain ⟨p,k⟩ := pair_power w h
  rw [obs_dst,← SevenAction.fourth,SevenMatrix.unit,p,Complex.I_sq,Pi.add_apply,Pi.neg_apply,
    Pi.add_apply,z,z]
  rcases k with ⟨r,t⟩|⟨r,t,m⟩
  · simp [r,t]
  simp [input_at,r,t,m]

theorem Ready.no_two (h : Ready s) (k : Contains s [16480,28672]) : False := by
  obtain ⟨A,d,_,x,y,n⟩ := h
  have e := congrArg A (two_cancel x y)
  rw [select_signed d.support (k 16480 (by simp)),map_neg,map_add,
    select_signed d.support (k 28672 (by simp))] at e
  exact n (by
    have g := neg_eq_self.mp e.symm
    rw [← two_smul ℂ] at g;exact (smul_eq_zero.mp g).resolve_left (by norm_num))

end

end Heptad
#print axioms Heptad.Ready.no_two
