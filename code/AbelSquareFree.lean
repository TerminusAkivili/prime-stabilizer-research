import AbelSquare
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {p : ℕ} [Fact p.Prime]

theorem cyclic_small (h : IsAddCyclic X) (p : ℕ) [Fact p.Prime] :
    Fintype.card (killed p X) ≤ p := by
  rw [← dual_killed]
  obtain ⟨u,hu⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp h
  have e (c : killed p (Dual X)) : c.val u ^ p = 1 := DFunLike.congr_fun
    (show p • c.val = 0 from c.property) u
  choose k ht using fun c => root_index (e c)
  have a : Function.Injective k := by
    intro c d eq
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    exact two_chars ((ht c).symm.trans (by rw [eq]; exact ht d)) x (by rw [hu];trivial)
  exact (Fintype.card_le_of_injective k a).trans_eq (ZMod.card p)

theorem large_by_dvd (h : p ∣ Fintype.card X) :
    p ≤ Fintype.card (killed p X) := by
  obtain ⟨x,hx,t⟩ := prime_in p h
  exact (axis_size hx t).ge.trans (count_le (AddSubgroup.zmultiples_le.mpr t))

theorem Critical.no_square (hf : Critical f) (h : IsAddCyclic X)
    (p : ℕ) [Fact p.Prime] : ¬ p*p ∣ Fintype.card X := by
  intro dv
  have k := le_antisymm (cyclic_small h p) (large_by_dvd ((dvd_mul_right p p).trans dv))
  have m : p ∣ Fintype.card (multiples p X) := by
    have w := count_n p X
    rw [k] at w
    rw [← w] at dv
    exact Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos dv
  obtain ⟨x,nx,tx⟩ := prime_in p m
  let u : X := x.val
  have ku : p • u=0 := congrArg Subtype.val tx
  have nu : u≠0 := fun e => nx (Subtype.ext e)
  have inc : killed p X ≤ multiples p X := by
    have t : AddSubgroup.zmultiples u = killed p X := count_eq
      (AddSubgroup.zmultiples_le.mpr ku) (by rw [k,axis_size nu ku])
    rw [← t]
    exact AddSubgroup.zmultiples_le.mpr x.property
  apply square_impossible (p:=p) hf
  · rw [tors,pair_killed,k,sq]
  · intro a ha b hb
    have ev (v w : Label X) (t : v∈tors p X) (s : w∈tors p X) : w.2 v.1=1 := by
      obtain ⟨y,e⟩ := inc (show v.1∈killed p X from congrArg Prod.fst t)
      have e' : p • y=v.1 := e
      rw [← e',AddChar.map_nsmul_eq_pow]
      exact DFunLike.congr_fun (show p • w.2 = 0 from congrArg Prod.snd s) _
    rw [skew_one,ev b a hb ha,ev a b ha hb]

end
end AbelPauli
#print axioms AbelPauli.Critical.no_square
