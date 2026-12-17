import HepSix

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

theorem Pair.symm (h : Pair s a b) : Pair s b a :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.symm⟩

theorem Pair.shear (h : Pair s a b) : Pair s a (a ^^^ b) := by
  obtain ⟨x,y,k,w,z⟩ := h
  refine ⟨x,x.add y,k,fun q => z ?_,fun q => w ?_⟩
  · simpa using xor_flip q
  simpa [← Nat.xor_assoc] using congrArg (a ^^^ ·) q.symm

def col (a b i : ℕ) := digit a i+4*digit b i

theorem col_lt (a b i : ℕ) : col a b i<16 := by
  unfold col;have := digit_lt a i;have := digit_lt b i;omega

def pickrow (a b r : ℕ) := if r=1 then a else if r=2 then b else a ^^^ b

theorem digit_pick (a b i r : ℕ) : digit (pickrow a b r) i=SevenColumns.row r (col a b i) := by
  have f : col a b i%4=digit a i := by unfold col;have := digit_lt a i;omega
  have g : col a b i/4=digit b i := by unfold col;have := digit_lt a i;omega
  simp only [pickrow,SevenColumns.row,f,g,beq_iff_eq]
  split_ifs <;> first | rfl | apply digit_sum

theorem Pair.change {m : ℕ × ℕ} (h : Pair s a b) (e : m∈matrices) :
    Pair s (pickrow a b m.1) (pickrow a b m.2) := by
  simp only [matrices,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h
  · exact h.shear
  · exact h.symm
  · change Pair s b (a ^^^ b);rw [Nat.xor_comm];exact h.symm.shear
  · exact h.shear.symm
  · change Pair s (a ^^^ b) b;rw [Nat.xor_comm];exact h.symm.shear.symm

theorem Pair.reduced (h : Pair s a b) :
    ∃ u v,Pair s u v ∧ col u v 6∈cases7 := by
  obtain ⟨e,w⟩ := SevenColumns.select _ (col_lt a b 6)
  refine ⟨_,_,h.change e,?_⟩
  rw [col,digit_pick,digit_pick];exact w

def row5 (a b : ℕ) := [col a b 1,col a b 2,col a b 3,col a b 4,col a b 5]

theorem sort5 (u v : ℕ) : ∃ a b c d e,(row5 u v).Perm [a,b,c,d,e] ∧
    a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e<16 := by
  let l := row5 u v
  let t := SevenSites.ordered l
  have r : t.Perm l := List.mergeSort_perm _ _
  have h : t.Pairwise (· ≤ ·) := by
    have p := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact le_total) l
    simpa [t,SevenSites.ordered] using p
  obtain ⟨a,b,c,d,e,q⟩ := SevenNormalize.length_five _ (r.length_eq.trans (show l.length=5 from rfl))
  rw [q] at r h
  have z : e∈l := r.mem_iff.mp (by simp)
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp] at h
  refine ⟨_,_,_,_,_,r.symm,by tauto,by tauto,by tauto,by tauto,?_⟩
  simp only [l,row5,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl|rfl|rfl <;> exact col_lt _ _ _

end

end Heptad
#print axioms Heptad.Pair.reduced
#print axioms Heptad.sort5
