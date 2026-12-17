import HepIndex
import HepTransport
import SevenFlagAudit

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
open SevenFlagData (groups table)
open SevenFlags (chart checkRow)

theorem xor16 (h : a<16) (k : b<16) : a ^^^ b<16 :=
  Nat.xor_lt_two_pow (n:=4) h k

theorem prod_join (e : SevenFlags.product b a c=true) : Joins a b c := by
  simp only [SevenFlags.product,Bool.and_eq_true,beq_iff_eq] at e
  constructor
  · rw [add_comm,← lab_add,lab_eq,e.1]
  have m : χ (wt (SevenFlags.clock b &&& sh a):B)*phaseI c =
      phaseI b*phaseI a := by
    rw [chi_pow,phaseI,phaseI,phaseI,← pow_add,← SevenAction.fourth,
      ← pow_add,← SevenAction.fourth (phase b+phase a)]
    unfold SevenMatrix.unit
    have r := e.2
    unfold sh
    congr 1
    omega
  rw [coupling,Nat.and_comm,m,mul_comm]

def Listed (l : Labels) := l∈groups

theorem Listed.check (p : Listed l) : checkRow table l=true :=
  List.all_eq_true.mp SevenFlagAudit.all_valid _ p

structure Index (l : Labels) : Prop where
  size : l.length=16
  id : l[0]! = 0
  bound : ∀ a∈l,a<32768
  nd : (l.map lab).Nodup
  plus : ∀ i<16,∀ j<16,Joins l[i]! l[j]! l[i ^^^ j]!

theorem nd_lab (h : (l.map (·%16384)).Nodup) : (l.map lab).Nodup := by
  have d := h.of_map _
  apply List.Nodup.map_on _ d
  exact fun _ a _ b e => (List.nodup_map_iff_inj_on d).mp h _ a _ b (lab_eq.mp e)

theorem Listed.index (p : Listed l) : Index l := by
  have e := p.check
  simp only [checkRow,Bool.and_eq_true] at e
  have h := e.1.1.1
  simp only [chart,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨z,id⟩,n⟩,b⟩,d⟩ := h
  obtain ⟨i,t⟩ := List.getElem?_eq_some_iff.mp id
  refine ⟨z,(getElem!_pos l 0 i).trans t,b,
    nd_lab (erase_full (n.trans (by rw [List.length_map,z]))),?_⟩
  intro a ha b hb
  rw [Nat.xor_comm];exact prod_join (d _ hb _ ha)

theorem Index.at_mem (h : Index l) (e : i<16) : l[i]!∈l := by
  have u := e.trans_eq h.size.symm
  rw [getElem!_pos l i u];exact List.getElem_mem _

theorem Index.locate (h : Index l) (e : a∈l) : ∃ i,i<16 ∧ l[i]! = a := by
  obtain ⟨j,k,rfl⟩ := List.mem_iff_getElem.mp e
  exact ⟨_,k.trans_eq h.size,getElem!_pos _ _ _⟩

theorem Index.present (h : Index l) : Present l := by
  refine ⟨h.id ▸ h.at_mem (by decide : 0<16),h.bound,h.nd,?_⟩
  intro a ha b hb
  obtain ⟨i,w,rfl⟩ := h.locate ha
  obtain ⟨j,k,rfl⟩ := h.locate hb
  exact ⟨_,h.at_mem (xor16 w k),h.plus _ w _ k⟩

end

end Heptad
#print axioms Heptad.Listed.index
#print axioms Heptad.Index.present
