import HepType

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
variable {o z r' : Code Reg} {K H : AddSubgroup (Label Reg)} {Y : Type} [Fintype Y]
   {V : Y → Code Reg} {p : Label Reg}

open SevenFlags (neg atom tokens key full levels parents kernels sumM potential fixedForm)
open SevenFlagData (groups table)
open SevenPaths (part)
open SevenGame (M factor m3)
open SevenAchieve (bound)
variable {G : Labels}

variable {cost : Score} {q : ℕ → Score}
open SevenAchieve (verify verifyAll listAt at_mem Plan)
open SevenPaths (aligns Placed word)
open SevenFirst (letters Counts target types available signed top)
variable {P : Plan} {b₀ : Counts}

theorem one_site (h : a<32768) (e : lab a≠0) :
    ∃ s,Fits s [0,a] := by
  apply Present.real
  have z : lab 0=0 := tag_zero _
  have q : phaseI 0=1 := pow_zero _
  refine ⟨by simp,by simp [h],by simp [z,Ne.symm e],?_⟩
  have f (i : ℕ) : Joins 0 i i := by simp [Joins,z,q]
  have g (i : ℕ) : Joins i 0 i := by simp [Joins,z,q]
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl|p
  · exact ⟨_,hj,f _⟩
  rcases List.mem_cons.mp hj with rfl|t
  · exact ⟨_,hi,g _⟩
  rw [List.mem_singleton] at p t;subst i j
  exact ⟨0,by simp,by rw [z,cancel2],by rw [q,mul_one,square]⟩

structure Question (a : ℕ) (s t : Code Reg) : Prop where
  axis : Axis a
  pos : Fits s [0,a]
  minus : Fits t [0,a+16384]

theorem Axis.ask (h : Axis a) : ∃ s t,Question a s t := by
  have b := h.2
  obtain ⟨s,k⟩ := one_site (by omega) h.ne
  obtain ⟨t,q⟩ := one_site (a:=a+16384) (by omega)
    (by rw [Ne,lab_zero];unfold Axis at h;omega)
  exact ⟨s,t,h,k,q⟩

theorem single_group (p : Fits s [0,a]) (u : Label Reg) :
    u∈s.group ↔ u=0 ∨ u=lab a := by
  rw [p.onto]
  simp [lab,eq_comm]

theorem Question.line (h : Question a s t) : t.group=s.group := by
  ext u
  rw [single_group h.minus,single_group h.pos,lab_eq.mpr
    (show (a+16384)%16384=a%16384 by omega)]

theorem Question.distinct (h : Question a s t) : s≠t := by
  intro k;subst t
  have e := (h.pos.signed (x:=a) (by simp)).unique
    (h.minus.signed (x:=a+16384) (by simp)) (lab_eq.mpr (by omega))
  omega

theorem Question.read (h : Question a s t) :
    Resolution s.group (two s t) ∧ Schedule 2 (fun i => (two s t i).proj) := by
  apply resolve_codes s.sign.iso
  · intro i;cases i
    · exact h.line
    rfl
  · intro i j;cases i <;> cases j <;> simp [two,h.distinct,h.distinct.symm]
  rw [← h.pos.length];simp

theorem Fits.pair_frame (p : Fits s [0,a]) (e : place π b=a) : AtFrame π s [0,b] := by
  intro i
  rw [← p.mem,List.mem_cons,List.mem_singleton,List.mem_cons,List.mem_singleton,← e]
  have j := Function.LeftInverse.injective (place_inv π)
  have z : place π i=place π 0 ↔ i=0 := j.eq_iff
  rw [place_zero] at z;rw [z,j.eq_iff]

theorem Question.projectors (h : Question a s t) (f : Reg → ℂ) :
    (2:ℂ) • s.proj f=f+obs a f ∧ (2:ℂ) • t.proj f=f-obs a f := by
  have e : obs 0 f=f := by
    change (phaseI 0)⁻¹ • shift (lab 0) f=_
    rw [show phaseI 0=1 from pow_zero _,inv_one,one_smul,lab,tag_zero,shift_zero]
  have v : obs (a+16384) f= -obs a f := by
    rw [obs,phase_up,lab_eq.mpr (show (a+16384)%16384=a%16384 by omega),inv_neg,LinearMap.smul_apply,neg_smul]
    rfl
  have p := h.pos.average f
  have q := h.minus.average f
  rw [← h.pos.length] at p;rw [← h.minus.length] at q
  constructor
  · simpa [e] using p.symm
  simpa [e,v,sub_eq_add_neg] using q.symm

end

end Heptad
#print axioms Heptad.Axis.ask
#print axioms Heptad.Question.read
#print axioms Heptad.Question.projectors
