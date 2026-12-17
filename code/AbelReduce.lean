import AbelCritical
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem big_nonray (hn : f≠0) (h : ¬Ray f) : 1 < Fintype.card X := by
  by_contra! k
  exact h (ray_of_size hn (k.trans Fintype.card_pos))

theorem Terminal.determined (t : Terminal f) (hn : f≠0) {u : Label X}
    (e : u ∈ modes f) (k : u≠0) : Ray f := by
  have ne : (⟨u,e⟩:modes f)≠0 := fun i => k (congrArg Subtype.val i)
  letI : Nontrivial (modes f) := ⟨_,_,ne⟩
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt
    (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance:Nontrivial (modes f))))
  letI := Fact.mk hp
  obtain ⟨v,hv,kp⟩ := prime_in p d
  have z : p • v.val = 0 := congrArg Subtype.val kp
  have vn : v.val ≠ 0 := fun i => hv (Subtype.ext i)
  have a : (addOrderOf v.val).Prime := by rwa [addOrderOf_eq_prime z vn]
  obtain ⟨c,_,s⟩ := v.property
  exact t.outcome a ⟨hn,c,s,fun _ _ => rfl⟩

theorem nonray_step (hn : f≠0) (h : ¬Ray f) (np : ¬(Fintype.card X).Prime) :
    ∃ u : Label X, (addOrderOf u).Prime ∧ ∃ g, Outcome u f g ∧ ¬Ray g := by
  by_contra! k
  have t : Terminal f := terminal_of_outcome k
  have c : Critical f := ⟨hn,t,fun _ e => by by_contra ne; exact h (t.determined hn e ne)⟩
  exact np (c.prime (big_nonray hn h))

end
end AbelPauli
#print axioms AbelPauli.nonray_step
