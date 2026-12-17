import TernaryMain

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

def touched (v : V n) (i : Fin n) : Prop := ¬(v.1 i=0 ∧ v.2 i=0)

instance decidableTouched (v : V n) : DecidablePred (touched v) :=
  fun i => inferInstanceAs (Decidable (¬(v.1 i=0 ∧ v.2 i=0)))

def weight (v : V n) := (univ.filter (touched v)).card
theorem weight_le (v : V n) : weight v≤n := by
  simpa using (card_le_univ (univ.filter (touched v)))

theorem weight_pos (h : v≠0) : 0<weight v := by
  apply card_pos.mpr
  by_contra e
  have t (i : Fin n) : v.1 i=0 ∧ v.2 i=0 :=
    not_not.mp fun g => e ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  exact h (Prod.ext (funext fun i => (t i).1) (funext fun i => (t i).2))

theorem support_perm (h : weight v=weight x) :
    ∃ e : Equiv.Perm (Fin n),∀ i,touched v (e i) ↔ touched x i := by
  have q : Fintype.card {i // touched x i}=Fintype.card {i // touched v i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype];exact h.symm
  let b := Fintype.equivOfCardEq q
  refine ⟨b.extendSubtype,fun i => ⟨?_,?_⟩⟩
  · intro g
    obtain ⟨j,p⟩ := b.surjective ⟨_,g⟩
    have t : b.extendSubtype j.val=b.extendSubtype i :=
      (b.extendSubtype_apply_of_mem _ j.property).trans (congrArg Subtype.val p)
    exact (b.extendSubtype.injective t) ▸ j.property
  intro g
  rw [b.extendSubtype_apply_of_mem _ g]
  exact (b ⟨_,g⟩).property

set_option maxHeartbeats 1500000 in
theorem match_local : ∀ a b c d : F, (a=0 ∧ b=0 ↔ c=0 ∧ d=0) →
    ∃ j : Fin 81,legal j.val=true ∧ localX j.val a b=c ∧ localZ j.val a b=d := by
  decide +kernel

theorem by_weight (h : weight v=weight x) : ∃ P : Action n,P.op v=x := by
  obtain ⟨e,he⟩ := support_perm h
  have t (i : Fin n) : v.1 (e i)=0 ∧ v.2 (e i)=0 ↔ x.1 i=0 ∧ x.2 i=0 :=
    not_iff_not.mp (he i)
  choose a b using fun i => match_local _ _ _ _ (t i)
  let p := List.ofFn (fun i => (a i).val)
  have u (i : Fin n) : atN p i=(a i).val := by simp [p,atN]
  have g (i : Fin n) : legal (atN p i)=true := by rw [u];exact (b i).1
  let L := relabel p e
  have ar := relabel_area e g
  refine ⟨⟨LinearEquiv.ofBijective L (symp_bij L ar),ar,relabel_mark e g⟩,?_⟩
  change relabel p e v=x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change localX (atN p i) _ _=_
    rw [u];exact (b i).2.1
  · change localZ (atN p i) _ _=_
    rw [u];exact (b i).2.2

end

end Ternary
#print axioms Ternary.by_weight
