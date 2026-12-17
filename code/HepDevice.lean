import HepHadamard
import HepGaussian
import HepLawful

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

theorem move_lt (e : SevenSlices.coordinates l δ=true) (hi : i<8) : δ.move[i]! < 8 := by
  simp only [SevenSlices.coordinates,Bool.and_eq_true] at e
  have m := e.1.1.1.1.2
  simp only [SevenSlices.permOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at m
  have k := hi.trans_eq m.1.1.1.symm
  rw [getElem!_pos δ.move i k];exact m.1.1.2 _ (List.getElem_mem _)

def device (δ : Decoder) :=
  (had δ.last).comp ((AbelPauli.diag (phase8 δ)).comp
    ((send8 δ.move).comp (fetch δ.slice)))

theorem device_safe (h : lawful8 δ=true) : Safe (device δ) := by
  have k := h
  simp only [lawful8,Bool.and_eq_true] at k
  exact (had_safe _).comp ((safe_diag (phase8_ray h)).comp
    ((send8_safe k.1.1.2).comp (fetch_safe k.1.1.1)))

def knob (δ : Decoder) (y i : Out) :=
  let k := at8 3 δ.move i
  hsign δ.last (k,y)*hmask δ.last (k,y)*phase8 δ k

theorem device_at (δ : Decoder) (f : Reg → ℂ) (y : Out) :
    device δ f y=∑ i,knob δ y i*f (at8 7 δ.slice i) := by
  change (∑ k : Out,(hsign δ.last (k,y)*hmask δ.last (k,y))*
      (phase8 δ k*(∑ i : Out,(if k=at8 3 δ.move i then (1:ℂ) else 0)*f (at8 7 δ.slice i))))=_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,knob]
  ring

def multiplier (δ : Decoder) (a i : ℕ) :=
  let k := δ.move[i]!
  let r := a ^^^ k
  if (r &&& δ.last)=r then I^(phaseGate δ k+2*wt (a &&& k &&& δ.last)) else 0

theorem at8_bin (n : ℕ) (l : Labels) (e : i<8) :
    at8 n l (bin 3 i)=bin n l[i]! := by rw [at8,num_bin e]

theorem knob_bin (e : SevenSlices.coordinates l δ=true) (hi : i<8) (ha : a<8) :
    knob δ (bin 3 a) (bin 3 i)=multiplier δ a i := by
  have k := move_lt e hi
  simp only [knob,at8_bin _ _ hi,hmask_num _ ha k,hsign_num _ _ k,phase8,num_bin (n:=3) k,multiplier]
  split <;> simp [pow_add,mul_comm]

theorem device_num (e : SevenSlices.coordinates l δ=true) (f : Reg → ℂ) (ha : a<8) :
    device δ f (bin 3 a)=∑ i ∈ range 8,
      multiplier δ a i*f (bin 7 δ.slice[i]!) := by
  rw [device_at,wire_sum]
  exact sum_congr rfl fun i hi => by
    have h : i<8 := mem_range.mp hi
    rw [knob_bin e h ha,at8_bin _ _ h]

end

end Heptad
#print axioms Heptad.device_safe
#print axioms Heptad.device_num
