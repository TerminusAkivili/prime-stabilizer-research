import AbelLarge
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem factors (m n : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Fintype.card (killed (m*n) X) ≤ Fintype.card (killed m X)*Fintype.card (killed n X) := by
  let A := (nsmulAddMonoidHom (α:=X) n).comp (killed (m*n) X).subtype
  rw [← count_map A]
  refine Nat.mul_le_mul (card_sub ?_) ?_
  · intro u
    change m • n • u.val=0
    rw [← mul_smul]
    exact u.property
  · refine Fintype.card_le_of_injective (fun u : A.ker =>
      (⟨u.val.val,u.property⟩ : killed n X)) ?_
    exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun v : killed n X => v.val) e))

theorem cyclic (small : ∀ p : ℕ, p.Prime → Fintype.card (killed p X) ≤ p) :
    IsAddCyclic X := by
  have k (n : ℕ) (hn : 0<n) : Fintype.card (killed n X) ≤ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : n=1
      · have t : killed 1 X = ⊥ := by ext; simp [mem_killed]
        subst n
        rw [← Nat.card_eq_fintype_card,t,AddSubgroup.card_bot]
      obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd e
      have hq' : 0<q := Nat.pos_of_ne_zero (by intro h; simp [hq,h] at hn)
      have lt : q<n := by rw [hq]; exact lt_mul_of_one_lt_left hq' hp.one_lt
      rw [hq]
      exact (factors p q X).trans (Nat.mul_le_mul (small _ hp) (ih q lt hq'))
  have ex : AddMonoid.ExponentExists X := ⟨Fintype.card X,Fintype.card_pos,fun _ => card_nsmul_eq_zero⟩
  obtain ⟨x,hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent ex
  apply isAddCyclic_of_card_le_addOrderOf x
  rw [hx,Nat.card_eq_fintype_card]
  apply le_trans _ (k _ (AddMonoid.exponent_pos.mpr ex))
  exact Fintype.card_le_of_injective
    (fun a : X => (⟨a,AddMonoid.exponent_nsmul_eq_zero _⟩:killed (AddMonoid.exponent X) X))
    (fun _ _ h => congrArg Subtype.val h)

theorem cyclic_coord (h : IsAddCyclic X) : Nonempty (X ≃+ ZMod (Fintype.card X)) := by
  obtain ⟨u,t⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp h
  exact ⟨(zmodAddEquivOfGenerator (g:=u) (fun x => by rw [t]; trivial)
    Nat.card_eq_fintype_card).symm⟩

theorem prime_in (p : ℕ) [Fact p.Prime] (h : p ∣ Fintype.card X) :
    ∃ x : X, x≠0 ∧ p • x=0 := by
  obtain ⟨x,e⟩ := exists_prime_addOrderOf_dvd_card p h
  refine ⟨x,?_,addOrderOf_dvd_iff_nsmul_eq_zero.mp e.dvd⟩
  rintro rfl
  rw [addOrderOf_zero] at e
  exact (Fact.out : p.Prime).ne_one e.symm

theorem axis_size {p : ℕ} [Fact p.Prime] {x : X} (ne : x ≠ 0) (h : p • x=0) :
    Fintype.card (AddSubgroup.zmultiples x)=p := by
  rw [Fintype.card_zmultiples,addOrderOf_eq_prime h ne]

theorem split_sum (A C : AddSubgroup X) (d : Disjoint A C)
    (h : Fintype.card A * Fintype.card C = Fintype.card X) :
    Nonempty (X ≃+ A × C) := by
  let F : A × C →+ X := {
    toFun u := u.1.val+u.2.val
    map_zero' := by simp
    map_add' a b := by simp; abel }
  have hi : Function.Injective F := by
    intro x y e
    have t : x.1.val-y.1.val = y.2.val-x.2.val := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm y.2.val]; exact e
    have k := AddSubgroup.disjoint_def.mp d (A.sub_mem x.1.property y.1.property)
      (t.symm ▸ C.sub_mem y.2.property x.2.property)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp k)) (Subtype.ext (sub_eq_zero.mp (t.symm.trans k)).symm)
  exact ⟨(AddEquiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,by rwa [Fintype.card_prod]⟩)).symm⟩

end
end AbelPauli
#print axioms AbelPauli.cyclic
#print axioms AbelPauli.split_sum
