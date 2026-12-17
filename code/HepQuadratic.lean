import HepAffine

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
open SevenSlices (Decoder GI rot atPhase phaseGate oct out)
open Complex (I)
variable {δ : Decoder}

def quartic : Dual (ZMod 4) where
  toFun a := I^a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add,← pow_add,← SevenAction.fourth (a.val+b.val)]
    rfl

theorem quartic_nat (n : ℕ) : quartic (n:ZMod 4)=I^n := by
  change I^(n:ZMod 4).val=_
  rw [ZMod.val_natCast,← SevenAction.fourth n];rfl

def qvalue (δ : Decoder) (x : Out) : ZMod 4 := phaseGate δ (num x)
def bend8 (δ : Decoder) (x y : Out) : ZMod 4 :=
  curvature (phaseGate δ) (num x) (num y)

theorem mod4 {u v : ℕ} (e : u%4=v%4) : (u:ZMod 4)=(v:ZMod 4) := by
  rw [← ZMod.natCast_mod u 4,e,ZMod.natCast_mod]

theorem bend_add (h : lawful8 δ=true) (x y z : Out) :
    bend8 δ x (y+z)=bend8 δ x y+bend8 δ x z := by
  simp only [lawful8,Bool.and_eq_true,oct,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  rw [bend8,bend8,bend8,num_add,← Nat.cast_add]
  exact mod4 (h.2 _ (num_lt x) _ (num_lt y) _ (num_lt z))

theorem qlaw (δ : Decoder) (x y : Out) :
    qvalue δ (x+y)=qvalue δ x+qvalue δ y+bend8 δ x y := by
  have q (n : ℕ) : ((4-n%4:ℕ):ZMod 4) = -(n:ZMod 4) := by
    rw [Nat.cast_sub (Nat.mod_lt n (by decide : 0<4)).le,ZMod.natCast_mod,
      show ((4:ℕ):ZMod 4)=0 by decide,zero_sub]
  simp only [qvalue,num_add,bend8,curvature,Nat.cast_add,q];abel

def phase8 (δ : Decoder) (x : Out) := I^phaseGate δ (num x)

theorem phase8_ray (h : lawful8 δ=true) : Ray (phase8 δ) := by
  let L (x : Out) : Out →+ ZMod 4 := {
    toFun := bend8 δ x
    map_add' := bend_add h x
    map_zero' := by
      simpa only [zero_add,left_eq_add] using bend_add h x 0 0 }
  have e := quad_ray quartic (qvalue δ) L (qlaw δ)
  simpa only [qvalue,quartic_nat,phase8] using e

end

end Heptad
#print axioms Heptad.phase8_ray
