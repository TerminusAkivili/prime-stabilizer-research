import AbelSpan
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

omit [Fintype Y] in
theorem count_map (A : X →+ Y) :
    Fintype.card A.range * Fintype.card A.ker = Fintype.card X := by
  have e := A.ker.index_mul_card
  rwa [AddSubgroup.index_ker,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at e

theorem count_le {S T : AddSubgroup X} (h : S ≤ T) :
    Fintype.card S ≤ Fintype.card T := by
  simpa only [Nat.card_eq_fintype_card] using AddSubgroup.card_le_of_le h

theorem count_eq {S T : AddSubgroup X} (h : S ≤ T) (e : Fintype.card T ≤ Fintype.card S) :
    S=T := AddSubgroup.eq_of_le_of_card_ge h (by simpa only [Nat.card_eq_fintype_card])

theorem card_sub {S : AddSubgroup Y} {A : X →+ Y} (h : ∀ x, A x ∈ S) :
    Fintype.card A.range ≤ Fintype.card S := by
  have t : A.range ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact h x
  simpa only [← Nat.card_eq_fintype_card] using AddSubgroup.card_le_of_le t

theorem inj_size {S : AddSubgroup X} {T : AddSubgroup Y} {A : X →+ Y}
    (hi : Function.Injective A) (h : ∀ x ∈ S, A x ∈ T) :
    Fintype.card S ≤ Fintype.card T := by
  apply Fintype.card_le_of_injective (fun v : S => (⟨A v,h _ v.property⟩:T))
  exact fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))

def killed (n : ℕ) (X : Type) [AddCommGroup X] :=
  (nsmulAddMonoidHom (α:=X) n).ker

def multiples (n : ℕ) (X : Type) [AddCommGroup X] :=
  (nsmulAddMonoidHom (α:=X) n).range

omit [Fintype X] in
theorem mem_killed (n : ℕ) (x : X) : x ∈ killed n X ↔ n • x = 0 := Iff.rfl

omit [Fintype X] in
theorem mem_multiples (n : ℕ) (x : X) : x ∈ multiples n X ↔ ∃ y, n • y=x := Iff.rfl

theorem count_n (n : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Fintype.card (multiples n X)*Fintype.card (killed n X)=Fintype.card X :=
  by
    simp only [← Nat.card_eq_fintype_card]
    exact (AddSubgroup.index_ker (nsmulAddMonoidHom (α:=X) n)) ▸
      (nsmulAddMonoidHom (α:=X) n).ker.index_mul_card

def restriction (S : AddSubgroup X) : Dual X →+ Dual S where
  toFun c := c.compAddMonoidHom S.subtype
  map_zero' := rfl
  map_add' _ _ := rfl

theorem dual_killed (n : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Fintype.card (killed n (Dual X)) = Fintype.card (killed n X) := by
  let A := restriction (multiples n X)
  have k : A.ker = killed n (Dual X) := by
    ext c
    change A c=0 ↔ n • c=0
    rw [AddChar.eq_zero_iff,AddChar.eq_zero_iff]
    constructor
    · intro h x
      rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow]
      exact h ⟨n • x,⟨x,rfl⟩⟩
    · rintro h ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := mem_multiples n y |>.mp hy
      exact (AddChar.map_nsmul_eq_pow c n x).trans (h x)
  have t : A.range = ⊤ := by
    apply eq_top_iff.mpr
    intro c _
    obtain ⟨d,h⟩ := extend c
    exact ⟨d,DFunLike.ext _ _ h⟩
  have e := count_map A
  simp only [← Nat.card_eq_fintype_card,k,t] at e
  simp only [Nat.card_eq_fintype_card] at e
  have top (Y : Type) [AddCommGroup Y] [Fintype Y] :
      Fintype.card (⊤ : AddSubgroup Y) = Fintype.card Y :=
    Fintype.card_congr (Equiv.Set.univ Y)
  rw [top,AddChar.card_eq,AddChar.card_eq] at e
  exact mul_left_cancel₀ Fintype.card_ne_zero (e.trans (count_n n X).symm)

theorem pair_killed (n : ℕ) (X : Type) [AddCommGroup X] [Fintype X] :
    Fintype.card (killed n (Label X)) = Fintype.card (killed n X)^2 := by
  let e : killed n (Label X) ≃ killed n X × killed n (Dual X) := {
    toFun v := (⟨v.val.1,congrArg Prod.fst ((mem_killed _ _).mp v.property)⟩,
      ⟨v.val.2,congrArg Prod.snd ((mem_killed _ _).mp v.property)⟩)
    invFun v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property v.2.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,dual_killed,sq]

theorem min_torsion {L : AddSubgroup (Label X)} (hl : perp L=L) (n : ℕ) :
    Fintype.card (killed n X) ≤ Fintype.card (killed n L) := by
  let A := (offset L).comp (killed n (Label X)).subtype
  have r : Fintype.card A.range ≤ Fintype.card (killed n (Dual L)) := by
    apply card_sub
    intro v
    change n • offset L v.val=0
    rw [← map_nsmul,show n • v.val=0 from v.property,map_zero]
  rw [dual_killed] at r
  have k : Fintype.card A.ker ≤ Fintype.card (killed n L) := by
    have sub (u : A.ker) : u.val.val ∈ L := by
      exact (le_of_eq hl) ((zero_offset _).mp u.property)
    apply Fintype.card_le_of_injective (fun u : A.ker =>
      (⟨⟨u.val.val,sub u⟩,Subtype.ext u.val.property⟩:killed n L))
    exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t => t.val.val) h))
  have t := Nat.mul_le_mul r k
  rw [count_map,pair_killed,← sq] at t
  exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.zero_le _) t

end
end AbelPauli
#print axioms AbelPauli.dual_killed
#print axioms AbelPauli.min_torsion
