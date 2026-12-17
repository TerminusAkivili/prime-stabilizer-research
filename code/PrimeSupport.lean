import PrimeCriterion
import PrimeDiscard

open Finset Real RankTransfer Amplification
open scoped BigOperators Classical
namespace Planar
noncomputable section
open Entropy
variable {p m b h : ℕ} [Fact p.Prime] {u : Corner}
         {J : Type} [Fintype J] {s β : ℝ}
local notation "F" => ZMod p
local notation "W" => Word Unit (Label p) m b

/-- Lemma 3.2 for one fixed nonzero difference. The left side is
the multiplicative value at a single chart. The overhead is m+1. -/
theorem grouped_supports (r : FourChart u) (graph : GraphRule r F)
    (hs : 0 < s) (hβ : s < β) (ht : β < 1)
    (T : Phases W J 0) (y : W → ℂ) (j : Design.Draw F Unit Unit J m b h)
    (k : Controls F h) (hk : k≠0) :
    let D := Design.byDiff F h m
    r.val (pack (∑ e ∈ D.zone (one p) j s k, D.chunk (one p) (simpleGate p) T y j k e)) ≤
      exp (wireLog F (Controls F h) m/u.wid) * (((m:ℝ)+1) *
        exp (-second s β (shearSaving u (dim F))*(D.S j.1 k).card)) := by
  intro D
  have pr := byDiff_cost r h m graph j.1 k (by simpa [Design.byDiff,differences])
  let d := second s β (shearSaving u (dim F))
  by_cases hd : 0 < d
  · refine group_price (g:=D.g.legs k) r (mask_test hs hβ ht hd) pr
      (D.chunk (one p) (simpleGate p) T y j k) ?_
    intro e he
    have good := (one p).covered (mem_filter.mp he).2
    exact ⟨_,good.1,good.2,fun M hm => D.shared (simple_valid p) T y j k e M hm⟩
  let K := fun i => permK (D.tile j.1 k i)
  have e0 : CoverTest 0 0 0 := Or.inl ⟨rfl,le_rfl⟩
  refine le_trans (group_price (g:=D.g.legs k) (K:=K) (S:=∅) r e0
    (by simp) (D.chunk (one p) (simpleGate p) T y j k) ?_) ?_
  · intro e he
    have good := (one p).covered (mem_filter.mp he).2
    refine ⟨∅,by simp,by simp,?_⟩
    intro M _
    simpa [K] using D.shared (simple_valid p) T y j k e (D.S j.1 k) good.1
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by
        rw [neg_zero,zero_mul]
        exact mul_nonneg (neg_nonneg.mpr (le_of_not_gt hd)) (Nat.cast_nonneg _)))
      (by positivity)) (exp_pos _).le

/-- Specialize the fixed-code estimate to the very same shears. -/
theorem omitted_shears [Nonempty J] [Nonempty (Slots Unit m b)] {a : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (hb : b=⌊(m:ℝ)*a⌋₊) (hs : 0 ≤ s)
    (c : Code F h m) (T : Phases W J 0) (y : W → ℂ) (hy : y 0 = 1)
    (close : distanceSq y (delta 0) ≤ 1/100) :
    let G := program (m:=m) (b:=b) (h:=h) (one p) (simpleGate p)
    let I := wire (Controls F h) (Data F m)
    (𝔼 t, 𝔼 a', 𝔼 j, distanceSq I (side G T y (c,t,a',j) -
      remove (one p) G T y s (Design.byDiff F h m).marks (c,t,a',j))) ≤
      mass I * ((101/100:ℝ)^2-1 + (101/100:ℝ)^2 *
        (prefactor (Fintype.card (Slots Unit m b)) (Fintype.card (Label p))^2 * exp s *
        ∑ k ∈ univ.erase 0, tail m a s (shears c k).card)) := by
  have hh := discarded_terms (simple_valid p).action ha hm hb (shear_balance _) hs shears c T y hy close
  simpa [viaDiff, Design.marks, Design.byDiff, differences] using hh

end
end Planar
#print axioms Planar.grouped_supports
#print axioms Planar.omitted_shears
