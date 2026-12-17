import HepAdaptive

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

open SevenFlags (mask)

theorem mask_cap (h : a<16) : mask a &&& full=mask a := by
  exact (show ∀ i : Fin 16,mask i.val &&& full=mask i.val by decide +kernel) ⟨_,h⟩

theorem mask_inj {a b : Fin 16} (h : mask a=mask b) : a=b := by
  have k : ∀ i j : Fin 16,mask i=mask j → i=j := by decide +kernel
  exact k _ _ h

def answer (G : Labels) (i : Fin 16) := part G full (full ^^^ mask i)

theorem Index.answer (g : Index G) (p : Fits s G) (i : Fin 16) :
    ∃ t,Fits t (Heptad.answer G i) ∧ t.group=s.group := by
  by_cases e : mask i=SevenFlags.full
  · rw [Heptad.answer,e,Nat.xor_self];exact ⟨_,g.full p,rfl⟩
  have k : mask i∈parents SevenFlags.full := parent_iff.mpr
    ⟨e,i.val,i.isLt,mask_cap i.isLt⟩
  obtain ⟨t,h⟩ := g.plain (valid_parent full_level k)
  obtain ⟨b,c⟩ := (g.full p).edge h g full_level k
  obtain ⟨z,r⟩ := c.fork b
  exact ⟨z,r.sibling h (g.full p) g,r.group⟩

theorem read_sign {x' y' : Bool} (h : Signed s (changeWord x' a)) (k : Signed s (changeWord y' a))
    : x'=y' := by
  cases x' <;> cases y' <;> first | rfl | exact False.elim ((show Signed s a from h).opposite k) |
    exact False.elim ((show Signed s a from k).opposite h)

theorem answer_ne {i j : Fin 16} (h : Fits s (answer G i)) (k : Fits s (answer G j)) :
    i=j := by
  apply mask_inj
  apply distinguish (mask_lt i.isLt) (mask_lt j.isLt)
  intro a
  by_cases w : a<16
  · have e := read_sign (h.at_part (keep_full.mpr w)) (k.at_part (keep_full.mpr w))
    rw [Nat.testBit_xor,Nat.testBit_xor,(keep_full.mpr w).2] at e
    simpa [keep,w] using e
  simp [keep,w]

theorem Index.resolve (g : Index G) (p : Fits s G) :
    ∃ V : Fin 16 → Code Reg,(∀ i,Fits (V i) (Heptad.answer G i)) ∧ Resolution s.group V := by
  choose V k b using g.answer p
  have r : Function.Injective V := fun i j e => answer_ne (k i) (e.symm ▸ k j)
  refine ⟨V,k,(resolve_codes s.sign.iso b r ?_).1⟩
  rw [Fintype.card_fin,← p.length,g.size]

theorem answer_key {u' : Fin 16} (g : Index G) (p : Fits s (answer G u')) :
    valueKey s=key (tokens G) full (full ^^^ mask u') := p.part_key g

end

end Heptad
#print axioms Heptad.answer_ne
#print axioms Heptad.Index.resolve
