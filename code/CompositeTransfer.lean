import UniformDescent
open Finset Real Yields RankTransfer
namespace Descent
noncomputable section

/-- Bounded systems. The continuous menu is evaluated on actual input
    states, with a uniform upper bound on the number of copies. -/
theorem bounded (U : Family) [TopologicalSpace U.S]
    (compact : ∀ ε, IsCompact {x | ε ≤ U.dist x})
    (prob : U.S → ℝ) (cont : Continuous prob)
    (hit : ∀ x, 0 < U.dist x → 0 < prob x)
    (c : ℝ) (pc : 0 < c) (single : ∀ x, c*prob x ≤ U.rate x) :
    Separated U := by
  intro ε hp
  by_cases h : {x | ε ≤ U.dist x}.Nonempty
  · obtain ⟨x,hx,low⟩ := (compact ε).exists_isMinOn h cont.continuousOn
    exact ⟨c*prob x,mul_pos pc (hit x (hp.trans_le hx)),fun y hy =>
      (mul_le_mul_of_nonneg_left (low hy) pc.le).trans (single y)⟩
  · exact ⟨1,one_pos,fun y hy => False.elim (h ⟨y,hy⟩)⟩

variable {γ : ℝ} {U : Family}

structure Repetition (U : Family) (γ : ℝ) where
  Y : U.S → Rate γ
  value : ∀ x, (Y x).value = U.rate x
  tensor : U.S → ℕ → U.S
  gap : ∀ x k, 0 < k → 1-U.gap (tensor x k) = (1-U.gap x)^k
  regroup : ∀ x k, 0 < k → ∀ n m, (Y (tensor x k)).attainable n m →
      (Y x).attainable (k*n) m

theorem uniform_rate (sep : Separated U) (R : Repetition U γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, c*U.dist s ≤ (R.Y s).value := by
  obtain ⟨b,bp,strong⟩ := sep (1/16) (by norm_num)
  have h : 0 < log 2+1 := by have := log_pos (by norm_num : (1:ℝ)<2); linarith
  have f := U.positive
  refine ⟨b*U.factor/(log 2+1),by positivity,?_⟩
  intro x
  have large (s) (hs : 1-U.gap s ≤ 1/2) : b ≤ (R.Y s).value := by
    rw [R.value]; exact strong s (by linarith [U.upper s])
  have r := Yields.amplify R.Y (fun s => 1-U.gap s) R.tensor R.gap R.regroup
    b large x (sub_nonneg.mpr (U.gap_range x).2) (sub_le_self _ (U.gap_range x).1)
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  linarith [mul_le_mul_of_nonneg_left (U.lower x) bp.le]

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Closure of the instrument model under independent repetition and
    regrouping, with the branch estimates on the output dictionaries.
    Each feasible moment m is specified on k copies of one block. -/
def Combined (A : Set (I → ℂ)) (x : I → ℂ) (Y : J → Rate γ) :=
  ∀ (k : J → ℕ) (b : J → ℝ),
    (∀ j, 0 < k j) → (∀ j, (Y j).attainable (k j) (exp (-(k j:ℝ)*b j))) →
    ∀ N : ℕ, 0 < N → (∀ j, k j ∣ N) →
    ∃ D : Conversion A x N, moment D ≤ (exp (-(∑ j, b j))) ^ N

theorem products (A : Set (I → ℂ)) (x y : I → ℂ)
    (Y : J → Rate γ) (compose : Combined A x Y) (hy : Decomposes A L y) :
    ‖bracket x y‖^2 ≤ (Fintype.card L:ℝ) * exp (-(∑ j, (Y j).value))*mass y := by
  let f (d : ℝ) := (Fintype.card L:ℝ) * exp (-(∑ j, ((Y j).value-d)))*mass y
  have cont : Continuous f := by unfold f; fun_prop
  have lower (d : ℝ) (hd : 0 < d) : ‖bracket x y‖^2 ≤ f d := by
    choose k b h using fun j => (Y j).approach d hd
    let N := ∏ j, k j
    have pos : 0 < N := prod_pos (fun j _ => (h j).1)
    obtain ⟨D,loss⟩ := compose k b (fun j => (h j).1) (fun j => (h j).2.2.2)
      N pos (fun j => dvd_prod_of_mem k (mem_univ j))
    have v := mass_nonneg y
    have step : moment D ≤ exp (-(∑ j, ((Y j).value-d))) ^ N :=
      loss.trans (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
        (neg_le_neg (sum_le_sum (fun j _ => (h j).2.2.1)))) N)
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) (by dsimp [f]; positivity) pos.ne').mp
    dsimp [f]
    rw [mul_pow,mul_pow]
    exact (finite_power D y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left step (by positivity)) (by positivity))
  by_contra! bad
  let W := {d | f d < ‖bracket x y‖^2}
  have op : IsOpen W := isOpen_lt cont continuous_const
  have z : (0:ℝ) ∈ W := by simpa [W,f] using bad
  obtain ⟨r,hr,v⟩ := Metric.isOpen_iff.mp op 0 z
  have hit : r/2 ∈ W := v (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,
    abs_of_pos (by positivity : 0 < r/2)]; linarith)
  exact not_lt.mpr (lower _ (by positivity : 0 < r/2)) hit

theorem approximation (R : Repetition U γ) (sep : Separated U) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : J → U.S) (A : Set (I → ℂ)) (x : I → ℂ),
    Combined A x (fun j => R.Y (z j)) →
    ∀ (L : Type) [Fintype L] (y : I → ℂ), Decomposes A L y →
      ‖bracket x y‖^2 ≤ (Fintype.card L:ℝ)*exp (-c*∑ j, U.dist (z j))*mass y := by
  obtain ⟨c,hc,low⟩ := uniform_rate sep R
  refine ⟨c,hc,?_⟩
  intro z A x compose L inst y hy
  refine (products A x y _ compose hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) (mass_nonneg _))
  rw [neg_mul,mul_sum]
  exact neg_le_neg (sum_le_sum (fun j _ => low (z j)))

end
end Descent
#print axioms Descent.approximation
