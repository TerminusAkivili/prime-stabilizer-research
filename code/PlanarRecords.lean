import PlanarSubtract
open Finset Real RankTransfer
open scoped BigOperators Classical
namespace Planar
noncomputable section

abbrev Pair (I : Type) := I × I
abbrev Machine (K E C Z Q X : Type) (m b : ℕ) :=
  C → Z → Word K E m b → Half Q X
abbrev Tests (K : Type) (m b : ℕ) := Pair (Assignment K m b)
abbrev Record (K C Z J : Type) (m b : ℕ) :=
  C × Tests K m b × Pair Z × Pair J

def sliceMass {Q X : Type} [Fintype X] (f : MatrixAt Q X) (q : Pair Q) :=
  ∑ u : Pair X, ‖f (q,u)‖^2

theorem splitMass {Q X : Type} [Fintype Q] [Fintype X] (f : MatrixAt Q X) :
    mass f = ∑ q, sliceMass f q := Fintype.sum_prod_type _

variable {K E C Z Q X J : Type} {m b : ℕ}
  [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] [Zero E]
  [Fintype C] [Fintype Z] [Fintype Q] [Fintype X] [Fintype J]
  (s : Schedule K E) (G : Machine K E C Z Q X m b)

structure Action (s : Schedule K E) (G : Machine K E C Z Q X m b) : Prop where
  ideal : ∀ c z u, Aligned (G c z) (G c u) 0
  gram : ∀ c q e f, (𝔼 a : Pair Z, sliceMass (join (G c a.1 e) (G c a.2 f)) q) ≤
    (Fintype.card X:ℝ) * (s.value e*s.value f)

def run (c : C) (σ : Assignment K m b) (a : Z) (e : Word K E m b) :=
  G c a (e ∘ σ)

def rule (l : ℝ) (S : Pair Q → Finset (Fin m)) (t : Tests K m b) :
    Select Q (Word K E m b) := fun q e => s.trim l (S q) (e.1 ∘ t.1) (e.2 ∘ t.2)

def waste (l : ℝ) (S : C → Pair Q → Finset (Fin m))
    (c : C) (t : Tests K m b) (a : Pair Z) (e : Pair (Word K E m b)) :=
  leftover (run G c t.1 a.1) (run G c t.2 a.2) 0 (rule s l (S c) t) e

def side (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (j : Record K C Z J m b) :=
  full T j.2.2.2 y (run G j.1 j.2.1.1 j.2.2.1.1) (run G j.1 j.2.1.2 j.2.2.1.2)

def remove (T : Phases (Word K E m b) J 0) (y : Word K E m b → ℂ)
    (l : ℝ) (S : C → Pair Q → Finset (Fin m)) (j : Record K C Z J m b) :=
  kept T j.2.2.2 y (run G j.1 j.2.1.1 j.2.2.1.1) (run G j.1 j.2.1.2 j.2.2.1.2)
    (rule s l (S j.1) j.2.1)

variable {G s}

omit [Fintype C] [Fintype Q] [Fintype E] [DecidableEq E] [DecidableEq K] in
theorem ideal_run (aG : Action s G) (c : C) (t : Tests K m b) (a : Pair Z) :
    Aligned (run G c t.1 a.1) (run G c t.2 a.2) 0 :=
  aG.ideal c a.1 a.2

omit [Fintype C] [Fintype Q] [Fintype E] [DecidableEq K] in
theorem avg_waste (aG : Action s G) (l : ℝ) (S : C → Pair Q → Finset (Fin m))
    (c : C) (q : Pair Q) (t : Tests K m b) (e : Pair (Word K E m b)) :
    (𝔼 a : Pair Z, sliceMass (waste s G l S c t a e) q) ≤
      (Fintype.card X:ℝ) *
        (if q.1=q.2 then (if e=(0,0) then 0 else 1)
         else s.omitted l (S c q) (e.1 ∘ t.1) (e.2 ∘ t.2)) := by
  let w := e.1 ∘ t.1
  let v := e.2 ∘ t.2
  let P := loose (0 : Word K E m b) (rule s l (S c) t) q e
  have h := aG.gram c q w v
  by_cases hp : P
  · have he (a : Pair Z) : sliceMass (waste s G l S c t a e) q =
        sliceMass (join (G c a.1 w) (G c a.2 v)) q := by
      simp only [sliceMass,waste,leftover,if_pos (show loose _ _ _ _ from hp)]
      rfl
    simp only [he]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases eq : q.1=q.2
    · have nz : e ≠ (0,0) := by simpa [P,loose,eq] using hp
      rw [if_pos eq,if_neg nz]
      exact mul_le_one₀ (s.value_range _).2 (s.value_range _).1 (s.value_range _).2
    · have bad : ¬s.trim l (S c q) w v := by simpa [P,loose,eq,rule,w,v] using hp
      rw [if_neg eq,Schedule.omitted,if_neg bad]
  · have hz (a : Pair Z) : sliceMass (waste s G l S c t a e) q = 0 := by
      simp [sliceMass,waste,leftover,show ¬loose _ _ _ _ from hp]
    simp only [hz,expect_const_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    split
    · split <;> norm_num
    · rw [Schedule.omitted]
      split
      · exact le_rfl
      · exact mul_nonneg (s.value_range _).1 (s.value_range _).1

end
end Planar
#print axioms Planar.avg_waste

