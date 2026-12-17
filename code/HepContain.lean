import HepPay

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

def Inside (s t : Code Reg) := ∀ a,Signed s a → Signed t a

theorem Inside.le (h : Inside s t) : s.group≤t.group := by
  intro u e
  obtain ⟨_,k,rfl⟩ := word_of _ _ e
  exact (h _ k).mem

theorem Inside.trans {z : Code Reg} (p : Inside s t) (q : Inside t z) : Inside s z :=
  fun a h => q _ (p a h)

theorem select_signed {Y : Type} [AddCommGroup Y] [Fintype Y] {A : Op Reg Y}
    (h : s.supports A) (a : Signed s i) (f : Reg → ℂ) : A (obs i f)=A f := by
  change A ((phaseI i)⁻¹ • shift (lab i) f)=_
  rw [map_smul,s.acts_on h ⟨_,a.mem⟩,Lift.phase,AddChar.zero_apply,div_one,a.phase,
    inv_smul_smul₀ (phase_ne i)]

theorem from_observable (h : i<32768) (e : ∀ f,s.proj (obs i f)=s.proj f) : Signed s i := by
  have g (f) : s.proj (shift (lab i) f)=phaseI i • s.proj f := by
    rw [← e f]
    change _=phaseI i • s.proj ((phaseI i)⁻¹ • shift (lab i) f)
    rw [map_smul,smul_inv_smul₀ (phase_ne i)]
  have t : lab i ∈ s.group := by
    rw [← s.leg_check,check_iff,link_iff]
    exact ⟨(phaseI i)⁻¹,inv_ne_zero (phase_ne i),fun f => by rw [shift_zero,g,inv_smul_smul₀
      (phase_ne i)]⟩
  obtain ⟨f,n⟩ := s.active
  have p := (s.acts_on s.fix ⟨_,t⟩ f).symm.trans (g f)
  exact ⟨h,t,by simpa [Lift.phase] using scalar_unique n p⟩

theorem supports_of_observables {Y : Type} [AddCommGroup Y] [Fintype Y] {A : Op Reg Y}
    (h : ∀ i,Signed s i → ∀ f,A (obs i f)=A f) : s.supports A := by
  intro f
  have p (u : s.group) : A ((s.sign.phase 0 u)⁻¹ • shift u f)=A f := by
    obtain ⟨i,e,t⟩ := word_of _ _ u.property
    have q : u=⟨_,e.mem⟩ := Subtype.ext t.symm
    rw [q,Lift.phase,AddChar.zero_apply,div_one,e.phase]
    exact h i e f
  rw [Code.proj,Lift.on_vec,map_smul,map_sum]
  simp only [p,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

theorem inside_iff : Inside s t ↔ s.supports t.proj := by
  constructor
  · intro h
    exact supports_of_observables fun a k => select_signed t.fix (h a k)
  intro h i g
  exact from_observable g.1 (select_signed h g)

theorem Inside.complete (h : Inside s t) (e : Fintype.card t.group≤Fintype.card s.group) :
    Inside t s := by
  intro a k
  have r := count_eq h.le e
  obtain ⟨b,p,v⟩ := word_of s (lab a) (by rw [r];exact k.mem)
  rw [k.unique (h b p) v.symm]
  exact p

theorem inside_eq (h : Inside s t) (e : Inside t s) : s=t := by
  obtain ⟨H,l⟩ := s
  obtain ⟨K,m⟩ := t
  have f : H=K := le_antisymm h.le e.le
  subst K
  have b : l.c=m.c := by
    funext u
    obtain ⟨i,k,r⟩ := word_of ⟨H,l⟩ u u.property
    rw [show u=⟨_,k.mem⟩ from Subtype.ext r.symm]
    exact k.phase.trans (h _ k).phase.symm
  cases l;cases m;cases b;rfl

theorem Fits.unique (h : Fits s l) (e : Fits t l) : s=t :=
  inside_eq (fun i b => e.signed ((h.mem i).mpr b)) (fun i b => h.signed ((e.mem i).mpr b))

end

end Heptad
#print axioms Heptad.inside_iff
#print axioms Heptad.inside_eq
#print axioms Heptad.Fits.unique
