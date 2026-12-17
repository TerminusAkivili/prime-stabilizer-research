import AbelCyclic
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

abbrev Bit := ZMod 2

theorem coord_of_prime {p : ℕ} [Fact p.Prime] (h : Fintype.card X=p) :
    Nonempty (X ≃+ ZMod p) := by
  have e : Nat.card X=p := by rwa [Nat.card_eq_fintype_card]
  have k := cyclic_coord (X:=X) (isAddCyclic_of_prime_card e)
  rwa [h] at k

theorem binary_plane (kill : ∀ x : X, (2:ℕ) • x=0)
    (h : 2 < Fintype.card X) (b : Fintype.card X ≤ 2*2) :
    Nonempty (X ≃+ Bit × Bit) := by
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  have a := axis_size hu (kill u)
  obtain ⟨v,hv⟩ : ∃ v : X, v ∉ AddSubgroup.zmultiples u := by
    by_contra! t
    have k := Fintype.card_le_of_injective (fun x => (⟨x,t x⟩:AddSubgroup.zmultiples u))
      (fun _ _ he => congrArg Subtype.val he)
    omega
  have vn : v≠0 := fun e => hv (e ▸ (AddSubgroup.zmultiples u).zero_mem)
  have c := axis_size vn (kill v)
  have di := prime_disjoint (A:=AddSubgroup.zmultiples u) (C:=AddSubgroup.zmultiples v)
    (by rw [c]; decide) (mt AddSubgroup.zmultiples_le.mp hv)
  have upper (T : AddSubgroup X) : Fintype.card T ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have eq := le_antisymm ((sum_size di).trans (upper _)) (by rwa [a,c])
  obtain ⟨e⟩ := split_sum _ _ di eq
  obtain ⟨s⟩ := coord_of_prime a
  obtain ⟨t⟩ := coord_of_prime c
  exact ⟨e.trans (s.prodCongr t)⟩

theorem Critical.odd_rest (hf : Critical f) (big : 2 < Fintype.card (killed 2 X)) :
    ¬ 2 ∣ Fintype.card (multiples 2 X) := by
  intro he
  let A := (nsmulAddMonoidHom (α:=X) 2).rangeRestrict
  obtain ⟨c,hc,ct⟩ := prime_in 2 (X:=Dual (multiples 2 X)) (by rwa [AddChar.card_eq])
  let v : Label X := (0,c.compAddMonoidHom A)
  have nv : v ∉ horizontal 2 X := by
    intro h
    exact hc ((AddChar.compAddMonoidHom_injective_left A
      (nsmulAddMonoidHom (α:=X) 2).rangeRestrict_surjective) (horizontal_mem.mp h).2)
  have vn : v≠0 := fun e => nv (e ▸ (horizontal 2 X).zero_mem)
  have tv : (2:ℕ) • v=0 := by
    refine Prod.ext (by simp [v]) ?_
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun ct (A x))
  have s := axis_size vn tv
  let B := horizontal 2 X
  let H := AddSubgroup.zmultiples v
  have di : Disjoint B H := prime_disjoint (by rw [s];decide)
    (mt AddSubgroup.zmultiples_le.mp nv)
  have j : B ≤ perp H := by
    apply orth.mpr
    rw [AddSubgroup.zmultiples_le]
    intro u hu
    rw [skew_one]
    have h := horizontal_mem.mp hu
    have a : A u.1=0 := Subtype.ext h.1
    simp [v,h.2]
    exact (congrArg c a).trans c.map_zero_eq_one
  have l : 2*2 < Fintype.card (B ⊔ H : AddSubgroup (Label X)) := by
    apply lt_of_lt_of_le _ (sum_size di)
    rw [s,show Fintype.card B=Fintype.card (killed 2 X) from width _ _]
    omega
  refine hf.exclude big (sum_iso (horiz_iso _ _) (axis_iso v) j) ?_ (lt_trans (by decide : 2 < 2*2) l) (fun _ => l)
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hu
  rw [smul_add,horiz_power _ _ _ hx,axis_killed tv _ hy,zero_add]

theorem Critical.shape (hf : Critical f) :
    Nonempty (X ≃+ ZMod (Fintype.card X)) ∨
      (¬ 2 ∣ Fintype.card (multiples 2 X)) ∧
      Nonempty (X ≃+ (Bit × Bit) × multiples 2 X) := by
  by_cases h : ∀ p : ℕ, p.Prime → Fintype.card (killed p X) ≤ p
  · exact Or.inl (cyclic_coord (cyclic h))
  push Not at h
  obtain ⟨p,hp,big⟩ := h
  letI := Fact.mk hp
  obtain ⟨rfl,upper⟩ := hf.small big
  have k := hf.odd_rest big
  obtain ⟨s⟩ := binary_plane (X:=killed 2 X) (fun x => Subtype.ext x.property) big upper
  have di : Disjoint (killed 2 X) (multiples 2 X) := by
    apply AddSubgroup.disjoint_def.mpr
    intro x hx hy
    by_contra hn
    let y : multiples 2 X := ⟨x,hy⟩
    have t := addOrderOf_eq_prime (p:=2) (x:=y) (Subtype.ext hx)
      (fun e => hn (congrArg Subtype.val e))
    have d := addOrderOf_dvd_card (x:=y)
    rw [t] at d
    exact k d
  obtain ⟨t⟩ := split_sum _ _ di (by rw [mul_comm,count_n])
  exact Or.inr ⟨k,⟨t.trans (s.prodCongr (AddEquiv.refl _))⟩⟩

end
end AbelPauli
#print axioms AbelPauli.Critical.shape
