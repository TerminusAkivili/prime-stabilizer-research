import AbelFlat
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem Critical.swap_sites {F : X × Y → ℂ} (h : Critical F) :
    Critical (fun t : Y × X => F (t.2,t.1)) := h.relabel AddEquiv.prodComm

theorem Critical.distinct {F : X × Y → ℂ} (h : Critical F)
    (p : (Fintype.card X).Prime) (q : (Fintype.card Y).Prime)
    (lt : Fintype.card X < Fintype.card Y) : False := by
  let E : X ≃ Dual X := Fintype.equivOfCardEq AddChar.card_eq.symm
  let U (i x : X) := E i x
  have ps (v : X → ℂ) : ∑ i, ‖∑ x, U i x*v x‖^2 =
      Fintype.card X * ∑ i, ‖v i‖^2 := by
    exact (Equiv.sum_comp E (fun c => ‖∑ x, c x*v x‖^2)).trans (transform v)
  have a (x : X) := is_flat q (h.test.row p x)
  have col (y : Y) {G : X → ℂ} (e : G = column F y) : G ≠ 0 → Ray G := by
    rw [e];exact h.swap_sites.test.row q y
  have b (y : Y) := is_flat p (col y rfl)
  have c (i : X) : DistinctPrimes.Flat (phaseOrder (Fintype.card Y))
      (DistinctPrimes.trans U (row F) i) := by
    apply is_flat q
    have eq : DistinctPrimes.trans U (row F) i = cut (fun x => (-E i) x) F := by
      funext y
      simp [DistinctPrimes.trans,U,cut,bracket,AddChar.map_neg_eq_conj,row,column]
    rw [eq]
    exact h.test.cut p (ray_char _)
  have cp : (phaseOrder (Fintype.card Y)).Coprime (phaseOrder (Fintype.card X)) := by
    have e : Fintype.card Y ≠ 2 := by have := p.two_le; omega
    rw [phaseOrder,if_neg e,phaseOrder]
    have t := Nat.coprime_of_lt_prime p.ne_zero lt q
    split
    · rename_i k
      rw [k] at t
      exact t.pow_right 2
    exact t
  obtain ⟨⟨x,y⟩,hx⟩ := Function.ne_iff.mp h.nonzero
  obtain ⟨r,s,e,⟨y',t⟩,_⟩ := DistinctPrimes.product U (row F)
    (fun i z => AddChar.norm_apply _ _) ps a b c lt p.one_lt cp ⟨x,y,hx⟩
  have k : F = pair r s := funext fun z => e z.1 z.2
  rw [k] at h
  exact h.no_left (col y' t (pair_parts h.nonzero).1) p.one_lt

end
end AbelPauli
#print axioms AbelPauli.Critical.distinct
