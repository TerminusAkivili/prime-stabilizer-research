import HepPack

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
open SevenFlags (clock)
open SevenColumns (cases7 matrices row transform)
variable {e t' : ℕ}
open SevenSieve (support label)
open SevenPairAll (first second)

open SevenPacked (pack digits slots count_pair)

theorem Member.commutes (h : Member s a) (p : Member s b) :
    comm a b=true := compatible.mp (s.sign.iso p.2 _ h.2)

theorem Base.parity (h : Base s) (m : Member s u) :
    wt (sh u &&& 63)%2=0 ∧ wt (clock u &&& 63)%2=0 := by
  have f := m.commutes (h.face_mem (a:=63) (by decide))
  have g := m.commutes (h.face_mem (a:=8064) (by decide))
  simp only [SevenSieve.comm,show SevenFlags.shift 63=63 by decide,show clock 63=0 by decide,
    show SevenFlags.shift 8064=0 by decide,show clock 8064=63 by decide,
    Nat.zero_and,Nat.and_zero,show wt 0=0 by decide,Nat.add_zero,zero_add,beq_iff_eq] at f g
  rw [Nat.and_comm] at f;exact ⟨g,f⟩

theorem pack63 (a b c d e t : ℕ) : wt (pack a b c d e t &&& 63)=
    a%2+b%2+c%2+d%2+e%2 := by
  rw [count_pair,slots,show digits 63=[1,1,1,1,1,1,0] by decide]
  simp [List.zipWith,add_assoc]

theorem packed_parity (h : Base s) (m : Member s (label a b c d e t')) :
    (a%2+b%2+c%2+d%2+e%2)%2=0 ∧
    (a/2%2+b/2%2+c/2%2+d/2%2+e/2%2)%2=0 := by
  have k := h.parity m
  rw [sh,(SevenPacked.components _ _ _ _ _ _).1,(SevenPacked.components _ _ _ _ _ _).2,
    pack63,pack63] at k
  exact k

theorem packed_start (m : Member s (label a b c d e t')) :
    Starts s (label a b c d e t') := by
  refine ⟨m,?_⟩
  rw [digit,sh,(SevenPacked.components _ _ _ _ _ _).1,(SevenPacked.components _ _ _ _ _ _).2]
  have j (a b c d e t : ℕ) : bit (pack a b c d e t) 0=0 :=
    (List.cons.inj (slots a b c d e t)).1
  rw [j,j]

theorem five (u v x y z : ℕ) (he : z<2) (p : (u+v+x+y+z)%2=0) :
    (((u+v)%2+x)%2+y)%2=z := by
  rw [Nat.mod_add_mod,add_assoc _ x y,Nat.mod_add_mod,← add_assoc];omega

theorem parity_fifth (h : Base s) (m : Member s (first a b c d e t'))
    (n : Member s (second a b c d e t')) (ha : a<16) (hb : b<16) (hc : c<16)
    (hd : d<16) (he : e<16) : a ^^^ b ^^^ c ^^^ d=e := by
  obtain ⟨r,q⟩ := packed_parity h m
  obtain ⟨z,w⟩ := packed_parity h n
  apply bin_inj (n:=4) (xor16 (xor16 (xor16 ha hb) hc) hd) he
  have k (i : Fin 4) : bit (a ^^^ b ^^^ c ^^^ d) i=bit e i := by
    simp only [SevenProduct.bit_xor]
    apply five _ _ _ _ _ (bit_bound _ _)
    fin_cases i
    · simpa [bit] using r
    · simpa [bit] using q
    · simpa [bit] using z
    simpa [bit,Nat.div_div_eq_div_mul] using w
  funext i;rw [bin,bin,k]

end

end Heptad
#print axioms Heptad.parity_fifth
#print axioms Heptad.packed_start
