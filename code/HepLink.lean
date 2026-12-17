import HepOutput
import SevenLink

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

open SevenUniversal (Coeff)
open SevenMatrix (entry)
open SevenDecoderTest (clifford)

theorem Fits.logical (p : Fits s l) (h : SevenCover.logical l a) :
    lab a∈perp s.group ∧ lab a∉s.group := by
  constructor
  · intro v hv
    obtain ⟨t,w,rfl⟩ := word_of _ _ hv
    exact compatible.mpr (h.2.2 t ((p.mem _).mpr w)).1
  intro k
  obtain ⟨b,d,f⟩ := word_of _ _ k
  exact (h.2.2 b ((p.mem _).mpr d)).2 ((lab_eq.mp f).trans (Nat.mod_eq_of_lt h.2.1))

theorem Fits.isometry (p : Fits s l) (d : ExactDecoder s A) : SevenMatrix.isometry l (coeffs A) := by
  intro i _ j _
  have k : Fintype.card s.group=16 := terminal_iff.mpr d.size
  rw [p.entries,k,← d.iso,bracket,wire_sum]
  norm_num [coeffs]

theorem Fits.clifford (p : Fits s l) (d : ExactDecoder s A) :
    SevenDecoderTest.clifford l (coeffs A) := by
  intro q h
  obtain ⟨u,v⟩ := p.logical h
  rw [← d.tested] at u v
  obtain ⟨t,b⟩ := d.live.from u
  obtain ⟨r,n,e,rfl⟩ := three_num t (fun z => v (check_iff.mpr (z ▸ b)))
  obtain ⟨m,w⟩ := sign_link d.live.ne e b
  refine ⟨r,m,n,e,fun j _ => ?_⟩
  have k : Fintype.card s.group=16 := terminal_iff.mpr d.size
  rw [p.observed q _ _ (fun a ha => (h.2.2 a ha).1),k,← d.iso,w,bracket_scale,out_bracket e,
    ← mul_assoc,← mul_assoc,Nat.cast_ofNat,mul_assoc 16 (pm m:ℂ)];rfl

theorem Fits.decoded (p : Fits s l) (d : ExactDecoder s A) (h : SevenUniversal.universal (coeffs A))
    (n : ∃ x y,A (input x y)≠0) : SevenLink.Decoded l (coeffs A) := by
  refine ⟨p.bound,h,safe_preserves d.live.safe,p.isometry d,?_,?_⟩
  · intro q a
    obtain ⟨r,m,n,e,w⟩ := p.clifford d q a
    exact ⟨r,m,n,e,fun j u => (SevenAction.reading a j j).symm.trans (w j u)⟩
  obtain ⟨x,y,t⟩ := n
  exact ⟨x,y,by rw [mass_coeffs];exact (mass_pos t).ne'⟩

theorem Ready.necessary (h : Ready s) (p : Fits s l) : SevenCover.necessary l := by
  obtain ⟨_,d,e,n⟩ := h.correct
  exact SevenLink.spectrum (p.decoded d e n)

end

end Heptad
#print axioms Heptad.Fits.isometry
#print axioms Heptad.Fits.clifford
#print axioms Heptad.Ready.necessary
