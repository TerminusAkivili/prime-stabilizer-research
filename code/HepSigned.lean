import HepLabels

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

open SevenFlags (clock neg)
open SevenSieve (comm)

theorem sh_mod (a : ℕ) : sh (a%16384)=sh a ∧ clock (a%16384)=clock a := by
  unfold sh SevenFlags.shift clock;omega

theorem sh_up (a : ℕ) : sh (a+16384)=sh a ∧ clock (a+16384)=clock a := by
  unfold sh SevenFlags.shift clock;omega

theorem phase_up (a : ℕ) : phaseI (a+16384)= -phaseI a := by
  have e : phase (a+16384)=phase a+2 := by
    change wt (sh _ &&& clock _)+2*((a+16384)/16384)=wt (sh _ &&& clock _)+2*(a/16384)+2
    rw [(sh_up a).1,(sh_up a).2];omega
  rw [phaseI,e,pow_add,Complex.I_sq,mul_neg,mul_one]

theorem neg_cases (a : ℕ) (h : a<32768) :
    (a<16384 ∧ neg a=a+16384) ∨ (16384≤a ∧ a=neg a+16384) := by
  have p : neg a%16384=a%16384 := by
    unfold SevenFlags.neg
    rw [show 16384=2^14 by rfl,Nat.xor_mod_two_pow]
    norm_num
  have q : neg a/16384=a/16384 ^^^ 1 := by
    unfold SevenFlags.neg
    rw [show 16384=2^14 by rfl,Nat.xor_div_two_pow];rfl
  rcases lt_or_ge a 16384 with k|k
  · rw [Nat.div_eq_of_lt k,Nat.zero_xor] at q;omega
  rw [show a/16384=1 by omega,Nat.xor_self] at q;omega

theorem neg_spec (h : a<32768) :
    neg a<32768 ∧ lab (neg a)=lab a ∧ phaseI (neg a)= -phaseI a := by
  rw [lab_eq]
  rcases neg_cases a h with ⟨b,t⟩|⟨b,t⟩
  · exact ⟨by omega,by omega,by rw [t,phase_up]⟩
  exact ⟨by omega,by omega,by conv => rhs;rw [t,phase_up,neg_neg]⟩

theorem neg_ne (h : a<32768) : neg a≠a := by
  rcases neg_cases a h with t|t <;> omega

theorem code_inj (ha : a<32768) (hb : b<32768) (l : lab a=lab b)
    (p : phaseI a=phaseI b) : a=b := by
  rw [lab_eq] at l
  have ne (u : ℕ) : phaseI u≠ -phaseI u := by
    intro e
    exact pow_ne_zero _ Complex.I_ne_zero (neg_eq_self.mp e.symm)
  rcases lt_trichotomy a b with t|t|t
  · rw [show b=a+16384 by omega,phase_up] at p
    exact (ne a p).elim
  · exact t
  rw [show a=b+16384 by omega,phase_up] at p
  exact (ne b p.symm).elim

def Signed (s : Code Reg) (a : ℕ) :=
  a<32768 ∧ ∃ h : lab a∈s.group,s.sign.c ⟨lab a,h⟩=phaseI a

theorem Signed.mem (h : Signed s a) : lab a∈s.group := h.2.choose
theorem Signed.phase (h : Signed s a) : s.sign.c ⟨lab a,h.mem⟩=phaseI a := h.2.choose_spec
theorem Signed.commutes (h : Signed s a) (k : Signed s b) : comm a b=true :=
  compatible.mp (s.sign.iso k.mem _ h.mem)

theorem Signed.unique (h : Signed s a) (k : Signed s b) (e : lab a=lab b) : a=b :=
  code_inj h.1 k.1 e (h.phase.symm.trans ((congrArg s.sign.c (Subtype.ext e)).trans k.phase))

theorem Signed.opposite (h : Signed s a) : ¬Signed s (neg a) :=
  fun k => neg_ne h.1 (k.unique h (neg_spec h.1).2.1)

theorem Signed.zero (s : Code Reg) : Signed s 0 := by
  have e : lab 0=0 := tag_zero 7
  refine ⟨by decide,?_⟩
  rw [e];refine ⟨s.group.zero_mem,?_⟩
  simpa only [phaseI,show phase 0=0 by decide,pow_zero] using s.sign.zero

theorem Signed.product (h : Signed s a) (k : Signed s b) :
    Signed s (SevenSieve.mul a b) := by
  have d := h.commutes k
  have u := lab_mul d
  refine ⟨mul_bound d,u.symm ▸ s.group.add_mem h.mem k.mem,?_⟩
  have m := s.sign.product ⟨_,h.mem⟩ ⟨_,k.mem⟩
  rw [h.phase,k.phase,signed_mul d] at m
  exact (congrArg s.sign.c (Subtype.ext u)).trans (mul_left_cancel₀ (dne _ _) m.symm)

end

end Heptad
#print axioms Heptad.Signed.product
#print axioms Heptad.Signed.unique
#print axioms Heptad.neg_spec
