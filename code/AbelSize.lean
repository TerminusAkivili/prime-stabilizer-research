import AbelSelected
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p n b : ℕ}

theorem join_upper (H K : AddSubgroup X) :
    Fintype.card (H ⊔ K : AddSubgroup X) ≤ Fintype.card H*Fintype.card K := by
  rw [← Fintype.card_prod]
  let m (t : H × K) : (H ⊔ K : AddSubgroup X) := ⟨t.1.val+t.2.val,
    AddSubgroup.mem_sup.mpr ⟨_,t.1.property,_,t.2.property,rfl⟩⟩
  refine Fintype.card_le_of_surjective m ?_
  rintro ⟨x,hx⟩
  obtain ⟨a,ha,c,hc,k⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨(⟨a,ha⟩,⟨c,hc⟩),Subtype.ext k⟩

theorem single_upper (hp : 0<p) {x : X} (h : p • x=0) :
    Fintype.card (AddSubgroup.zmultiples x) ≤ p := by
  rw [Fintype.card_zmultiples]
  exact Nat.le_of_dvd hp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)

theorem bounded_span (hp : 0<p) (t : ∀ x : X,p • x=0) (U : Finset X) (i : X) :
    ∃ M : AddSubgroup X, Fintype.card M ≤ p^U.card ∧ ∀ j∈U,j-i∈M := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨⊥,?_,by simp⟩
    simp only [card_empty,pow_zero,← Nat.card_eq_fintype_card,AddSubgroup.card_bot,le_refl]
  | @insert x U h ih =>
    obtain ⟨M,k,u⟩ := ih
    refine ⟨M ⊔ AddSubgroup.zmultiples (x-i),?_,?_⟩
    · rw [card_insert_of_notMem h,pow_succ]
      exact (join_upper _ _).trans (Nat.mul_le_mul k (single_upper hp (t _)))
    intro j hj
    rcases mem_insert.mp hj with rfl|l
    · exact AddSubgroup.mem_sup.mpr ⟨0,M.zero_mem,_,AddSubgroup.mem_zmultiples _,zero_add _⟩
    exact AddSubgroup.mem_sup.mpr ⟨_,u _ l,0,(AddSubgroup.zmultiples _).zero_mem,add_zero _⟩

def Reduced (M : AddSubgroup Y) := Y ⧸ M

instance reducedGrp (M : AddSubgroup Y) : AddCommGroup (Reduced M) :=
  inferInstanceAs (AddCommGroup (Y ⧸ M))
instance reducedFin (M : AddSubgroup Y) : Fintype (Reduced M) :=
  Fintype.ofFinite (Y ⧸ M)

def factorMap (s : X →+ Y) (M : AddSubgroup Y) : X →+ Reduced M :=
  (QuotientAddGroup.mk' M).comp s

omit [Fintype X] [Fintype Y] in
theorem factor_onto {s : X →+ Y} (hs : Function.Surjective s) (M : AddSubgroup Y) :
    Function.Surjective (factorMap s M) := (QuotientAddGroup.mk'_surjective M).comp hs

omit [Fintype X] [Fintype Y] in
theorem factor_ker (s : X →+ Y) (M : AddSubgroup Y) (x : X) :
    x ∈ (factorMap s M).ker ↔ s x∈M := QuotientAddGroup.eq_zero_iff _

omit [Fintype X] [Fintype Y] in
theorem same_factor (s : X →+ Y) (M : AddSubgroup Y) (z : X) {i : Y} (h : i-s z∈M) :
    ∀ x, s x=i → factorMap s M x=factorMap s M z := by
  intro x e
  rw [← sub_eq_zero,← map_sub,← AddMonoidHom.mem_ker,factor_ker,map_sub,e]
  exact h

/-- The induction keeps a bound on the image of multiplication by the next
exponent. On a section of size L this bound is multiplied by at most L. -/
structure Reading (s : X →+ Y) (n p b : ℕ) : Prop where
  onto : Function.Surjective s
  torsion : ∀ y : Y,p • y=0
  bound : ∃ B : AddSubgroup X, Fintype.card B ≤ b ∧ ∀ x, s x=0 → n • x∈B

theorem Reading.small {s : X →+ Y} (h : Reading s n p b) (M : AddSubgroup Y) :
    Fintype.card (multiples n (factorMap s M).ker) ≤ Fintype.card M*b := by
  let K := (factorMap s M).ker
  obtain ⟨B,sz,t⟩ := h.bound
  choose a ha using h.onto
  have hv (v : multiples n K) : ∃ x : K, n • x=v.val := v.property
  choose x eq using hv
  let j (v : multiples n K) := s (x v).val
  have m (v : multiples n K) : j v∈M := (factor_ker _ _ _).mp (x v).property
  have k (v : multiples n K) : v.val.val - n • a (j v) ∈ B := by
    have e := t ((x v).val - a (j v)) (by rw [map_sub,ha];exact sub_self _)
    rw [smul_sub] at e
    rwa [← eq]
  let L (v : multiples n K) : M × B := (⟨_,m v⟩,⟨_,k v⟩)
  refine le_trans (Fintype.card_le_of_injective L ?_) ?_
  · intro v w e
    have i : j v=j w := congrArg (fun t : M × B => t.1.val) e
    have c : v.val.val - n • a (j v)=w.val.val - n • a (j w) :=
      congrArg (fun t : M × B => t.2.val) e
    rw [i,sub_left_inj] at c
    exact Subtype.ext (Subtype.ext c)
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_left _ sz

end
end AbelPauli
#print axioms AbelPauli.Reading.small
#print axioms AbelPauli.bounded_span
