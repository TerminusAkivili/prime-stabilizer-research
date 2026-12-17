import AbelOrbit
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

theorem Live.no_locks (h : Live A)
    (e : Fintype.card (checks A)*Fintype.card Y=Fintype.card X) :
    locks A=⊥ := by
  have a : Fintype.card (locks A)=1 := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α:=X))
    rw [← h.size,e,mul_one]
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp a
  exact eq_bot_iff.mpr fun v hv => show v=0 from
    congrArg Subtype.val ((hx ⟨v,hv⟩).trans (hx 0).symm)

theorem Live.to_any (h : Live A)
    (e : Fintype.card (checks A)*Fintype.card Y=Fintype.card X)
    (v : Label Y) : ∃ u,links A u v := by
  apply h.to
  rw [h.no_locks e];intro w hw
  rw [show w=0 from hw,skew_zero]

end
end AbelPauli
#print axioms AbelPauli.Live.to_any
