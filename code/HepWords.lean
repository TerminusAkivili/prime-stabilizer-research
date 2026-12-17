import HepSigned
import SevenAxis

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

open SevenSieve (comm)
open SevenFlags (neg)

theorem lift_sq (s : Code Reg) (u : s.group) : s.sign.c u^2=u.val.2 u.val.1 := by
  have v : u+u=0 := Subtype.ext (show u.val+u.val=0 by
    rw [← two_nsmul];exact (binary 7).labels _)
  rw [sq,s.sign.product,v,s.sign.zero,mul_one]

theorem choose_sign (h : a<32768) (e : lab a∈s.group) : Signed s a ∨ Signed s (neg a) := by
  have u := (lift_sq s ⟨_,e⟩).trans (square a).symm
  rw [← sq,sq_eq_sq_iff_eq_or_eq_neg] at u
  rcases u with u|u
  · exact .inl ⟨h,e,u⟩
  obtain ⟨z,r,q⟩ := neg_spec h
  refine .inr ⟨z,r ▸ e,?_⟩
  exact (congrArg s.sign.c (Subtype.ext r)).trans (u.trans q.symm)

theorem word_of (s : Code Reg) (v : Label Reg) (e : v∈s.group) :
    ∃ a,Signed s a ∧ lab a=v := by
  obtain ⟨a,h,rfl⟩ := lab_lt v
  have m : a<32768 := by omega
  rcases choose_sign m e with b|b
  · exact ⟨a,b,rfl⟩
  exact ⟨_,b,(neg_spec m).2.1⟩

def marked (s : Code Reg) := (range 32768).filter (Signed s)
@[simp] theorem word_mem : a∈marked s ↔ Signed s a := by
  simp only [marked,mem_filter,mem_range,and_iff_right_of_imp (fun h : Signed s a => h.1)]

theorem word_sum (s : Code Reg) {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (g : s.group → M) (e : ∀ a (h : Signed s a),f a=g ⟨lab a,h.mem⟩) :
    ∑ a∈marked s,f a=∑ u:s.group,g u := by
  refine sum_bij (fun a h => ⟨lab a,(word_mem.mp h).mem⟩) (fun _ _ => mem_univ _)
    (fun _ h _ t p => (word_mem.mp h).unique (word_mem.mp t) (congrArg Subtype.val p)) ?_
    (fun _ h => e _ (word_mem.mp h))
  intro u _
  obtain ⟨a,h,p⟩ := word_of _ _ u.property
  exact ⟨a,word_mem.mpr h,Subtype.ext p⟩

@[simp] theorem marked_size (s : Code Reg) : (marked s).card=Fintype.card s.group := by
  simpa using word_sum s (fun _ => (1:ℕ)) (fun _ => 1) (fun _ _ => rfl)

structure Fits (s : Code Reg) (l : Labels) : Prop where
  nd : l.Nodup
  mem : ∀ a,a∈l ↔ Signed s a

theorem display (s : Code Reg) : Fits s (marked s).toList :=
  ⟨nodup_toList _,fun _ => mem_toList.trans word_mem⟩

theorem Fits.set (h : Fits s l) : l.toFinset=marked s := by ext;simp [h.mem]
theorem Fits.length (h : Fits s l) : l.length=Fintype.card s.group := by
  rw [← List.toFinset_card_of_nodup h.nd,h.set,marked_size]

theorem Fits.signed (h : Fits s l) {x : ℕ} (e : x∈l) : Signed s x := (h.mem x).mp e
theorem Fits.bound (h : Fits s l) : ∀ x∈l,x<32768 := fun _ b => (h.signed b).1

theorem Fits.group (h : Fits s l) : SevenAxis.Group l := by
  refine ⟨(h.mem _).mpr (.zero s),?_,fun _ k _ t =>
    (h.mem _).mpr ((h.signed k).product (h.signed t)),fun _ k _ t => (h.signed k).commutes (h.signed t)⟩
  intro x k e
  have := (h.signed e).unique (h.signed k) (lab_eq.mpr (by omega))
  omega

theorem fits_of (nd : l.Nodup) (h : ∀ a∈l,Signed s a) (e : l.length=Fintype.card s.group) :
    Fits s l := by
  have u : l.toFinset⊆marked s := fun _ k => word_mem.mpr (h _ (List.mem_toFinset.mp k))
  have q := eq_of_subset_of_card_le u (by rw [marked_size,List.toFinset_card_of_nodup nd,e])
  exact ⟨nd,fun a => by rw [← List.mem_toFinset,q,word_mem]⟩

end

end Heptad
#print axioms Heptad.choose_sign
#print axioms Heptad.word_sum
#print axioms Heptad.Fits.group
