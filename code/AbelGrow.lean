import AbelCount
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} {H B K : AddSubgroup (Label X)}

theorem prime_disjoint {A C : AddSubgroup X}
    (hc : (Fintype.card C).Prime) (n : ¬ C ≤ A) : Disjoint A C := by
  have e := AddSubgroup.card_dvd_of_le (show A ⊓ C ≤ C from inf_le_right)
  simp only [Nat.card_eq_fintype_card] at e
  rcases (Nat.dvd_prime hc).mp e with h|h
  · exact disjoint_iff.mpr (AddSubgroup.card_eq_one.mp (by simpa using h))
  · exact False.elim (n ((le_of_eq (count_eq inf_le_right h.ge).symm).trans inf_le_left))

theorem sum_size {A C : AddSubgroup X} (h : Disjoint A C) :
    Fintype.card A * Fintype.card C ≤ Fintype.card (A ⊔ C : AddSubgroup X) := by
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun u : A × C => (⟨u.1.val+u.2.val,
    AddSubgroup.mem_sup.mpr ⟨_,u.1.property,_,u.2.property,rfl⟩⟩ : (A ⊔ C : AddSubgroup X))) ?_
  intro x y he
  have e : x.1.val+x.2.val=y.1.val+y.2.val := congrArg Subtype.val he
  have t : x.1.val-y.1.val = y.2.val-x.2.val := by rw [sub_eq_sub_iff_add_eq_add,add_comm y.2.val]; exact e
  have k := AddSubgroup.disjoint_def.mp h (A.sub_mem x.1.property y.1.property)
    (t.symm ▸ C.sub_mem y.2.property x.2.property)
  have n := sub_eq_zero.mp k
  rw [n] at e
  exact Prod.ext (Subtype.ext n) (Subtype.ext (add_left_cancel e))

omit [Fintype X] in
theorem axis_iso (u : Label X) :
    AddSubgroup.zmultiples u ≤ perp (AddSubgroup.zmultiples u) := by
  rw [AddSubgroup.zmultiples_eq_closure]
  exact closure_iso (by simp)

omit [Fintype X] in
theorem compatible_axes {u v : Label X} (h : skew u v=1) :
    AddSubgroup.zmultiples u ≤ perp (AddSubgroup.zmultiples v) := by
  let T : Set (Label X) := {u,v}
  have i : AddSubgroup.closure T ≤ perp (AddSubgroup.closure T) := by
    apply closure_iso
    simp [T,h,(skew_sym _ _).mp h]
  have a : AddSubgroup.zmultiples u ≤ AddSubgroup.closure T :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure (by simp [T]))
  have b : AddSubgroup.zmultiples v ≤ AddSubgroup.closure T :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure (by simp [T]))
  exact a.trans (i.trans (rev b))

omit [Fintype X] in
theorem sum_iso (i : B ≤ perp B) (j : H ≤ perp H) (h : B ≤ perp H) :
    B ⊔ H ≤ perp (B ⊔ H) := by
  rw [perp_sup]
  exact sup_le (le_inf i h) (le_inf (orth.mp h) j)

theorem slice_size (B H : AddSubgroup (Label X)) :
    Fintype.card B ≤ Fintype.card H * Fintype.card (B ⊓ perp H : AddSubgroup (Label X)) := by
  let A := (offset H).comp B.subtype
  have a : Fintype.card A.range ≤ Fintype.card H := by
    have e : Fintype.card (Dual H) = Fintype.card H := AddChar.card_eq
    rw [← e]
    exact Fintype.card_le_of_injective (fun x : A.range => x.val) Subtype.val_injective
  have b : Fintype.card A.ker ≤ Fintype.card (B ⊓ perp H : AddSubgroup (Label X)) := by
    refine Fintype.card_le_of_injective (fun x : A.ker => (⟨x.val.val,x.val.property,
      (zero_offset _).mp x.property⟩ : (B ⊓ perp H : AddSubgroup (Label X)))) ?_
    intro x y he
    have tv : x.val.val=y.val.val := congrArg (fun z : (B ⊓ perp H : AddSubgroup (Label X)) => z.val) he
    exact Subtype.ext (Subtype.ext tv)
  exact (count_map A).ge.trans (Nat.mul_le_mul a b)

theorem enlarge (i : B ≤ perp B) (j : H ≤ perp H) (q : (Fintype.card H).Prime)
    (b : Torsion p B) (h : Torsion p H) (bk : K ≤ B) (kh : K ≤ perp H) :
    ∃ L, L ≤ perp L ∧ Torsion p L ∧ K ≤ L ∧ H ≤ L ∧ Fintype.card B ≤ Fintype.card L := by
  by_cases e : H ≤ B
  · exact ⟨B,i,b,bk,e,le_rfl⟩
  have t : B ⊓ perp H ≤ perp (B ⊓ perp H) :=
    inf_le_left.trans (i.trans (rev inf_le_left))
  refine ⟨(B ⊓ perp H) ⊔ H,sum_iso t j inf_le_right,?_,
    (le_inf bk kh).trans le_sup_left,le_sup_right,?_⟩
  · intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hu
    rw [smul_add,b _ hx.1,h _ hy,zero_add]
  · refine (slice_size B H).trans ?_
    rw [mul_comm]
    exact sum_size ((prime_disjoint q e).mono_left inf_le_left)

end
end AbelPauli
#print axioms AbelPauli.enlarge
