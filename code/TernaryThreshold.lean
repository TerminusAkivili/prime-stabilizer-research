import TernarySector

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {D : Objective n} {ok : Op (W n) (W 1) → Prop}

def chance (n m : ℕ) : ℝ := (m : ℝ)/6^n
theorem chance_nn (n m : ℕ) : 0≤chance n m := by unfold chance;positivity
theorem chance_mono {i j : ℕ} (e : i≤j) : chance n i≤chance n j :=
  div_le_div_of_nonneg_right (by exact_mod_cast e) (by positivity)
theorem chance_sum {I : Type} [Fintype I] (n : ℕ) (v : I → ℕ) :
    chance n (∑ i,v i)=∑ i,chance n (v i) := by simp [chance,sum_div]

/-- Conditions relating a terminal score to the retained physical wire. -/
structure Calibrated (D : Objective n) (f : W n → ℂ) (ok : Op (W n) (W 1) → Prop) : Prop where
  clear : Unlocked ok
  upper : ∀ {r} {k : Fin r → V n} (a : Good k), n=r+1 → ∀ (s : W r) A,
    GoodRecord ok (sector a s) A → mass ((sector a s).proj f)≤chance n (D.last k s)
  lower : ∀ {r} {k : Fin r → V n} (a : Good k), n=r+1 → ∀ s : W r,
    chance n (D.last k s)=0 ∨
      Wins ok (sector a s) ∧ chance n (D.last k s)=mass ((sector a s).proj f)

def budget (D : Objective n) (S : Code (W n)) (w : ℝ) :=
  ∃ (r d : ℕ) (k : Fin r → V n) (s : W r) (a : Good k),
    n=r+d+1 ∧ S=sector a s ∧ w=chance n (D.adaptive d k s)

theorem rank_end (a : Good k)
    (e : Fintype.card (group k)*Fintype.card (W 1)=Fintype.card (W n)) : n=r+1 := by
  rw [a.card,cardW,cardW,pow_one,← pow_succ] at e
  exact ((Nat.pow_right_inj (by decide : 1<3)).mp e).symm

theorem quota (a : Good k) (e : n=r+1) (z : Fintype.card K * Fintype.card (W 1)≤Fintype.card (W n))
    (b : group k≤K) : group k=K := by
  apply count_eq b
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=W 1))
  exact z.trans_eq (width a e).symm

theorem Calibrated.barrier (c : Calibrated D f ok) : Barrier ok f (budget D) := by
  refine ⟨c.clear,?_,?_,?_⟩
  · rintro _ _ ⟨_,_,_,_,_,_,_,rfl⟩;exact chance_nn _ _
  · rintro _ _ ⟨r,d,k,s,a,h,rfl,rfl⟩ A l o m b
    have e := l.clear (c.clear _ l o)
    rw [b,sector_group] at e
    have y := rank_end a e
    rw [show d=0 by omega,Objective.adaptive]
    exact c.upper a y s A ⟨l,m,b,o⟩
  rintro _ _ ⟨r,d,k,s,a,h,rfl,rfl⟩ K i z j
  rw [sector_group] at j
  cases d with
  | zero => exact (j.ne (quota a (by omega) z j.le)).elim
  | succ d =>
    obtain ⟨v,b,t⟩ := advance i j
    refine ⟨F,_,fun y => sector (a.next b) (sn s y),
      fun y => chance n (D.adaptive d (sn k v) (sn s y)),resolves_next a b s,
      extend_check a b s,fun y => ⟨group_strict b,t,_,_,_,_,a.next b,by omega,rfl,rfl⟩,?_⟩
    rw [← chance_sum]
    exact chance_mono (D.bound_a b d s)

end

end Ternary
#print axioms Ternary.Calibrated.barrier
