import AbelFlow
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

theorem locks_le_comp (A : Op X Y) (B : Op Y Z) : locks B ≤ locks (B.comp A) :=
  fun _ h => lock_iff.mpr ((links.zero A).comp (lock_iff.mp h))

theorem middle (p : Live A) (q : Live B) (n : B.comp A ≠ 0)
    (s : links A u v) (t : links B b w) (l : links (B.comp A) u w) :
    v-b ∈ locks A ⊔ checks B := by
  rw [← twice (locks A ⊔ checks B),perp_sup,mem_perp]
  rintro y ⟨hy,hg⟩
  obtain ⟨x,a⟩ := p.to hy
  obtain ⟨z,c⟩ := q.from hg
  have e : skew v y=skew b y :=
    (s.skew a p.ne).symm.trans ((l.skew (a.comp c) n).trans (t.skew c q.ne).symm)
  rw [skew_swap,neg_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  change skew y b * skew y (-v) = 1
  have eq : skew y b=skew y v := by
    rw [skew_swap,skew_swap y v]
    simpa [AddChar.map_neg_eq_conj] using congrArg (starRingEnd ℂ) e.symm
  rw [eq,mul_comm,back]

set_option maxHeartbeats 750000 in
/-- The unsigned relation for a composed nonzero path ignores all
earlier Pauli eigenvalues, including random replacement outcomes. -/
theorem Live.compose_iff (p : Live A) (q : Live B) (n : B.comp A ≠ 0) :
    links (B.comp A) u w ↔ ∃ v,links A u v ∧ links B v w := by
  constructor
  · intro l
    have h := Live.mk (q.safe.comp p.safe) n
    obtain ⟨v,a⟩ := p.from (rev (checks_le A B) (l.in_source h))
    obtain ⟨b,c⟩ := q.to (rev (locks_le_comp A B) (l.in_target h))
    have mid := middle p q n a c l
    rw [AddSubgroup.mem_sup] at mid
    obtain ⟨i,hi,j,hj,e⟩ := mid
    refine ⟨v-i,by simpa using a.sub (lock_iff.mp hi),?_⟩
    rw [show v-i=b+j by
      calc
        _ = b+(v-b)-i := by abel
        _ = _ := by rw [← e];abel]
    simpa using c.add (check_iff.mp hj)
  · rintro ⟨y,s,t⟩; exact s.comp t

theorem Live.size (h : Live A) :
    Fintype.card (checks A) * Fintype.card Y = Fintype.card X * Fintype.card (locks A) := by
  choose p hp using fun v : perp (locks A) => h.to v.property
  let E : (checks A) × (perp (locks A)) → modes (matrix A) := fun x =>
    ⟨jointLabel (p x.2+x.1) x.2,by
      change links _ _ _
      simpa using (hp x.2).add (check_iff.mp x.1.property)⟩
  have b : Function.Bijective E := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ e
      have g := merge_inj (congrArg Subtype.val e)
      have t : j=l := Subtype.ext g.2
      subst l
      have z : i=k := Subtype.ext (add_left_cancel ((mirror X).injective g.1))
      rw [z]
    · rintro ⟨t,ht⟩
      obtain ⟨x,y,rfl⟩ := jointly t
      have a : links A x y := ht
      let v : perp (locks A) := ⟨y,a.in_target h⟩
      have u : x-p v ∈ checks A := check_iff.mpr (by simpa [v] using a.sub (hp v))
      refine ⟨(⟨_,u⟩,v),Subtype.ext ?_⟩
      change jointLabel (p v+(x-p v)) y=jointLabel x y
      rw [add_sub_cancel]
  have k := Fintype.card_congr (Equiv.ofBijective E b)
  rw [Fintype.card_prod,h.ray.size,Fintype.card_prod] at k
  apply mul_right_cancel₀ (Fintype.card_ne_zero (α:=Y))
  calc
    _ = Fintype.card (checks A)*Fintype.card Y^2 := by ring
    _ = _ := by rw [← perp_size (locks A),← mul_assoc,k];ring

theorem Live.clear (h : Live A) (p : ∀ v ∈ locks A,v=0) :
    Fintype.card (checks A) * Fintype.card Y = Fintype.card X := by
  have e : locks A=⊥ := eq_bot_iff.mpr fun v hv => p v hv
  rw [h.size,e];simp

end
end AbelPauli
#print axioms AbelPauli.Live.compose_iff
#print axioms AbelPauli.Live.clear
