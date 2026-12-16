/-
The two binary operations are different: a recorded fork sums the disjoint
outcomes, and a policy choice picks exactly one.  Thus recording the sum
inside a choice enforces use of a common continuation.  All terminal masses
are integer counts, in units of 6^(-n), split by disjoint target orbit.
-/
import StrangePlan
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace StrangeGame
open StrangePlan

inductive Tree where
  | pay (r x y : Nat)
  | fork (l r : Tree)
  | choose (l r : Tree)

def count (g : Goal) (r x y : Nat) : Nat :=
  match g with
  | .reflection => r
  | .xi => x
  | .conjugate => y
  | .either => x+y
  | .flat => r+x+y

def value (g : Goal) : Tree → Nat
  | .pay r x y => count g r x y
  | .fork a b => value g a + value g b
  | .choose a b => max (value g a) (value g b)

/-- Independent randomization and aborts are permitted. -/
inductive Earns (g : Goal) : Tree → ℝ → Prop where
  | fail (t) : Earns g t 0
  | leaf (r x y) : Earns g (.pay r x y) (count g r x y)
  | both {a b v w} : Earns g a v → Earns g b w → Earns g (.fork a b) (v+w)
  | left {a b v} : Earns g a v → Earns g (.choose a b) v
  | right {a b v} : Earns g b v → Earns g (.choose a b) v
  | mix {a v w s} : 0 ≤ s → s ≤ 1 → Earns g a v → Earns g a w →
      Earns g a (s*v+(1-s)*w)

theorem dominates {g t z} (h : Earns g t z) : z ≤ (value g t : ℝ) := by
  induction h with
  | fail t => exact Nat.cast_nonneg _
  | leaf => simp [value]
  | both _ _ ha hb => rw [value, Nat.cast_add]; exact add_le_add ha hb
  | left _ ih =>
    rw [value]
    exact le_trans ih (Nat.cast_le.mpr (Nat.le_max_left _ _))
  | right _ ih =>
    rw [value]
    exact le_trans ih (Nat.cast_le.mpr (Nat.le_max_right _ _))
  | mix hs hs1 _ _ hv hw =>
    have h := add_le_add (mul_le_mul_of_nonneg_left hv hs)
      (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hs1))
    linarith

theorem attained (g : Goal) (t : Tree) : Earns g t (value g t) := by
  induction t with
  | pay r x y => exact .leaf r x y
  | fork a b ha hb => rw [value, Nat.cast_add]; exact .both ha hb
  | choose a b ha hb =>
    rw [value]
    rcases Nat.le_total (value g a) (value g b) with h|h
    · rw [Nat.max_eq_right h]; exact .right hb
    · rw [Nat.max_eq_left h]; exact .left ha

def Chances (n : Nat) (g : Goal) (t : Tree) : Set ℝ :=
  {z | ∃ v, Earns g t v ∧ z = v / (6:ℝ)^n}

theorem is_optimal (n : Nat) (g : Goal) (t : Tree) :
    IsGreatest (Chances n g t) ((value g t:ℝ) / (6:ℝ)^n) := by
  refine ⟨⟨_,attained g t,rfl⟩,?_⟩
  rintro z ⟨v,hv,rfl⟩
  exact div_le_div_of_nonneg_right (dominates hv) (pow_nonneg (by norm_num) _)

/-- In the manuscript's order: all, reflection, either phase, xi, conjugate. -/
def values (t : Tree) : List Nat :=
  [value .flat t, value .reflection t, value .either t, value .xi t, value .conjugate t]

theorem five (n : Nat) (t : Tree) (a b c d e : Nat) (h : values t = [a,b,c,d,e]) :
    IsGreatest (Chances n .flat t) (a/(6:ℝ)^n) ∧
    IsGreatest (Chances n .reflection t) (b/(6:ℝ)^n) ∧
    IsGreatest (Chances n .either t) (c/(6:ℝ)^n) ∧
    IsGreatest (Chances n .xi t) (d/(6:ℝ)^n) ∧
    IsGreatest (Chances n .conjugate t) (e/(6:ℝ)^n) := by
  simp only [values, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨is_optimal _ _ _,is_optimal _ _ _,is_optimal _ _ _,is_optimal _ _ _,is_optimal _ _ _⟩

end StrangeGame
