import AbelAffine
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

def silence (c : Dual X) : AddSubgroup X where
  carrier := {x | c x=1}
  zero_mem' := AddChar.map_zero_eq_one _
  add_mem' := fun {x y} hx hy => by
    change c x=1 at hx
    change c y=1 at hy
    change c (x+y)=1
    rw [AddChar.map_add_eq_mul,hx,hy,one_mul]
  neg_mem' := fun {x} hx => by
    change c x=1 at hx
    change c (-x)=1
    simpa [hx] using back c x

variable {u : Label X}

theorem clock_order (p : (addOrderOf u).Prime) (k : IsClock u) :
    addOrderOf u * Fintype.card (silence u.2) = Fintype.card X := by
  let r := addOrderOf u
  letI : Fact r.Prime := ⟨p⟩
  have z : r • u.2=0 := congrArg Prod.snd (addOrderOf_nsmul_eq_zero u)
  obtain ⟨a,t⟩ := phase_coord z
  have s : a.ker=silence u.2 := by
    ext x
    change a x=0 ↔ u.2 x=1
    rw [← t,← ZMod.injective_stdAddChar.eq_iff (a:=a x) (b:=0),AddChar.map_zero_eq_one]
  have m : a.range = ⊤ := by
    obtain ⟨x,hx⟩ : ∃ x, a x≠0 := by
      by_contra! h
      have e : u.2=0 := AddChar.eq_zero_iff.mpr fun x => by rw [← t,h,AddChar.map_zero_eq_one]
      have eq : u=0 := Prod.ext k e
      rw [eq,addOrderOf_zero] at p;exact Nat.not_prime_one p
    have e : AddSubgroup.zmultiples (a x)=⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_zmultiples,ZMod.card,
        addOrderOf_eq_prime (p:=r) (by rw [nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]) hx]
    exact eq_top_iff.mpr (e ▸ AddSubgroup.zmultiples_le.mpr (show a x∈a.range from ⟨x,rfl⟩))
  have b : Nat.card a.range=r := by
    rw [m]
    exact (Nat.card_congr (Equiv.Set.univ (ZMod r))).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])
  have o := count_map a
  simp only [← Nat.card_eq_fintype_card,b,s] at o ⊢
  exact o

omit [Fintype X] in
theorem coset_iff (c : Dual X) (x y : X) :
    (∃ z : silence c, y=x+z.val) ↔ c y=c x := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [AddChar.map_add_eq_mul,show c z.val=1 from z.property,mul_one]
  intro h
  have e : y-x ∈ silence c := by
    change c (y-x)=1
    rw [sub_eq_neg_add,AddChar.map_add_eq_mul,h,back]
  exact ⟨⟨_,e⟩,by change y=x+(y-x); abel⟩

theorem clock_piece (c : Dual X) (x y : X) (f : X → ℂ) :
    push (silence c).subtype x (pull (silence c).subtype x f) y =
      if c y=c x then f y else 0 := by
  rw [push_pull _ _ Subtype.val_injective]
  simp only [AddSubgroup.subtype_apply,coset_iff]

theorem clock_projection (k : IsClock u) (x : X)
    (hn : pull (silence u.2).subtype x f ≠0) :
    Outcome u f (push (silence u.2).subtype x (pull (silence u.2).subtype x f)) := by
  refine ⟨?_,u.2 x,?_,?_⟩
  · intro e
    apply hn
    funext y
    exact (push_at _ x Subtype.val_injective _ y).symm.trans (congrFun e _)
  · funext y
    simp only [shift,show u.1=0 from k,add_zero,clock_piece,Pi.smul_apply,smul_eq_mul]
    split <;> simp_all
  intro v t
  apply sum_congr rfl
  intro y _
  rw [clock_piece]
  split
  · rfl
  rename_i e
  have w := congrFun t y
  simp only [shift,show u.1=0 from k,add_zero,Pi.smul_apply,smul_eq_mul] at w
  have z : v y=0 := by by_contra ne;exact e (mul_right_cancel₀ ne w)
  simp [z]

theorem clock_decode (k : IsClock u) (e : Outcome u f g) :
    ∃ x : X, push (silence u.2).subtype x (pull (silence u.2).subtype x f) = g := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp e.nz
  obtain ⟨a,ha,h⟩ := e.orth
  have t (y : X) (hy : g y≠0) : u.2 y=a := by
    apply mul_right_cancel₀ hy
    simpa [shift,show u.1=0 from k] using congrFun ha y
  refine ⟨x,?_⟩
  funext y
  rw [clock_piece,t x hx]
  split
  · rename_i hy
    have z : shift u (point y) = a • point y := by
      funext j
      by_cases s : j=y <;> simp [point,shift,show u.1=0 from k,s,hy]
    simpa [bracket,point] using h _ z
  rename_i ne
  by_contra n
  exact ne (t _ (Ne.symm n))

end
end AbelPauli
#print axioms AbelPauli.clock_order
#print axioms AbelPauli.clock_projection
#print axioms AbelPauli.clock_decode
