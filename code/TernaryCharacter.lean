import TernaryOpt
import StrangeFourier

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open StrangePhase ComplexConjugate

def ch (t : F) := ω^t.val

@[simp] theorem ch_0 : ch 0=1 := by simp [ch]
@[simp] theorem ch_1 : ch 1=ω := by rw [ch,show (1:F).val=1 by decide,pow_one]
theorem ch_nat (a : ℕ) : ch a=ω^a := by rw [ch,ZMod.val_natCast,← pow_reduced]
theorem ch_add (a b : F) : ch (a+b) = ch a*ch b := by
  rw [← ZMod.natCast_zmod_val a,← ZMod.natCast_zmod_val b,← Nat.cast_add,
    ch_nat,ch_nat,ch_nat,pow_add]

theorem ch_neg (a : F) : ch (-a)=conj (ch a) := by
  have e : -a=2*a := (by decide : ∀ t : F,-t=2*t) a
  rw [e,show (2:F)=↑(2:ℕ) by decide,← ZMod.natCast_zmod_val a,← Nat.cast_mul,
    ch_nat,ch_nat,pow_mul,StrangeFourier.sq_bar,map_pow]

theorem ch_unit (t : F) : ch t*conj (ch t)=1 := by rw [← ch_neg,← ch_add,add_neg_cancel,ch_0]
@[simp] theorem ch_abs (t : F) : Complex.normSq (ch t)=1 := by
  exact Complex.ofReal_injective (by rw [← Complex.mul_conj,ch_unit,Complex.ofReal_one])

theorem ch_ne (a : F) : ch a≠0 := by
  intro h
  have := ch_unit a
  simp [h] at this

theorem omega_ne : ω≠1 := by
  intro h
  have := quad
  rw [h] at this
  norm_num at this

theorem casesF (a : F) : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ x : F,x=0 ∨ x=1 ∨ x=2) a

theorem ch_eq_one (a : F) : ch a=1 ↔ a=0 := by
  rcases casesF a with h|h|h
  · simp [h]
  · simp [h,omega_ne]
  · have : (2:F) = -1 := by decide
    rw [h,this,ch_neg,ch_1]
    have ne : conj ω≠1 := by
      intro t
      apply omega_ne
      simpa using congrArg (starRingEnd ℂ) t
    simp [ne]

theorem ch_inj : Function.Injective ch := by
  intro a b h
  apply sub_eq_zero.mp
  rw [← ch_eq_one,sub_eq_add_neg,ch_add,h,ch_neg,ch_unit]

theorem dot_add (x y z : W r) : dot (x+y) z=dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_scale (a : F) (x y : W r) : dot (a • x) y=a*dot x y := by
  simp [dot,mul_sum,mul_assoc]

theorem dot_flip (x y : W r) : dot x y=dot y x := by simp [dot,mul_comm]

theorem mark_neg (v : V n) : mark (-v)=mark v := by simp [mark]

/-- No conditioning on a rare branch. The denominator of this
unnormalized characteristic is 2^n 3^r for every syndrome. -/
def wave (k : Fin r → V n) (s : W r) (v : V n) : ℂ :=
  ∑ x : W r,ch (dot x s)*(mark (v+lin k x) : ℂ)

variable {k h : Fin r → V n} {P : Action n} {s t : W r}

theorem wave_rel (g : Good k) (a : Rel P k h s t) (v : V n) :
    wave k s v=wave h t (P.op v) := by
  obtain ⟨e,u⟩ := a.bij g
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change _=ch (dot (e x) t) * _
  simp only [LinearEquiv.coe_toEquiv,(u x).2,← (u x).1,← map_add,P.keep]

theorem wave_shift (k : Fin r → V n) (s : W r) (v : V n) (y : W r) :
    wave k s (lin k y+v)=ch (-dot y s) * wave k s v := by
  rw [wave,wave,mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft y)
  intro x
  change _ = _ * (ch (dot (y+x) s) * _)
  rw [dot_add,ch_add,← mul_assoc,← mul_assoc,← ch_add,neg_add_cancel,ch_0,one_mul]
  simp only [Equiv.coe_addLeft,map_add,add_assoc,add_left_comm]

theorem wave_neg (k : Fin r → V n) (s : W r) (v : V n) :
    wave k s (-v)=conj (wave k s v) := by
  rw [wave,wave,map_sum]
  apply Fintype.sum_equiv (Equiv.neg (W r))
  intro x
  change _=conj (ch (dot (-x) s) * (mark (v+lin k (-x)) : ℂ))
  have e : dot (-x) s = -dot x s := by simp [dot,neg_mul,sum_neg_distrib]
  rw [e,ch_neg,map_mul,starRingEnd_self_apply,map_neg,show -v+lin k x= -(v+ -lin k x) by abel,
    mark_neg]
  simp

def power (k : Fin r → V n) (s : W r) (v : V n) := Complex.normSq (wave k s v)
@[simp] theorem power_neg (k : Fin r → V n) (s : W r) (v : V n) :
    power k s (-v)=power k s v := by simp [power,wave_neg]
@[simp] theorem power_shift (k : Fin r → V n) (s : W r) (v : V n) (y : W r) :
    power k s (lin k y+v)=power k s v := by simp [power,wave_shift]

end

end Ternary
#print axioms Ternary.wave_rel
#print axioms Ternary.wave_shift
#print axioms Ternary.power_neg
