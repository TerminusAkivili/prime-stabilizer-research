import HepMove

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

theorem count_list (l : List ℕ) (a : ℕ) :
    l.count a=(l.map fun i => if i=a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.count_cons,beq_iff_eq,ih,List.map_cons,List.sum_cons,add_comm]

theorem fibers (f : Fin n → ℕ) (a : ℕ) :
    Fintype.card {i // f i=a}=(List.ofFn f).count a := by
  rw [count_list,List.map_ofFn,List.sum_ofFn,Fintype.card_subtype]
  simp only [Function.comp_apply,sum_boole,Nat.cast_id]

theorem reorder {f g : Fin n → ℕ} (e : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ π : Equiv.Perm (Fin n),∀ i,g (π i)=f i := by
  let r (a : ℕ) : {i // f i=a} ≃ {i // g i=a} :=
    Fintype.equivOfCardEq (by rw [fibers,fibers,e.count_eq])
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight r).trans (Equiv.sigmaFiberEquiv g)),fun i => ?_⟩
  exact (r (f i) ⟨i,rfl⟩).2

theorem erase_nd (l : List ℕ) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,erase_nd _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem erase_card (l : List ℕ) : l.eraseDups.length=l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (erase_nd l)]
  exact congrArg Finset.card (by ext;simp)

theorem erase_full (e : l.eraseDups.length=l.length) : l.Nodup := by
  rw [erase_card] at e
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=(l:Multiset ℕ))).mp e

theorem at7 (f : ℕ → ℕ) : (List.range 7).map f=List.ofFn fun i : Fin 7 => f i := by rfl

theorem perm_move (h : SevenSieve.permOK a=true) :
    ∃ π : Perm,∀ i : Fin 7,SevenSieve.moveBit a i=(π i).val := by
  simp only [SevenSieve.permOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at h
  let l := (List.range 7).map (SevenSieve.moveBit a)
  have z : l.length=7 := by simp [l]
  have n : l.Nodup := erase_full (h.2.trans z.symm)
  rw [show l=List.ofFn (fun i : Fin 7 => SevenSieve.moveBit a i) from at7 _,
    List.nodup_ofFn] at n
  let f (i : Fin 7) : Fin 7 :=
    ⟨_,h.1 (SevenSieve.moveBit a i) (List.mem_map_of_mem (List.mem_range.mpr i.isLt))⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp
    (fun _ _ p => n (congrArg Fin.val p))),fun _ => rfl⟩

end

end Heptad
#print axioms Heptad.reorder
#print axioms Heptad.erase_card
#print axioms Heptad.perm_move
