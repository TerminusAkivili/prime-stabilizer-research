import RankTransfer
open Finset Real
namespace Yields
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {R : ℕ}

def count (a : Fin R → J) (j : J) := (univ.filter (fun i => a i=j)).card
def blockMoment (b : J → ℝ) (k : J → ℕ) (a : Fin R → J) :=
  ∏ j, exp (-(k j:ℝ)*b j) ^ (count a j / k j)
def grouped (prob b : J → ℝ) (k : J → ℕ) (R : ℕ) :=
  ∑ a : Fin R → J, (∏ i, prob (a i)) * blockMoment b k a

theorem floor_bound (γ : ℝ) (b : J → ℝ) (k : J → ℕ)
    (hk : ∀ j, 0 < k j) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ γ) (a : Fin R → J) :
    blockMoment b k a ≤ exp (∑ j, γ*k j) * ∏ i, exp (-b (a i)) := by
  have e : (∑ j, (count a j : ℝ)*(-b j)) = ∑ i, -b (a i) := by
    rw [← sum_fiberwise univ a (fun i => -b (a i))]
    apply sum_congr rfl
    intro j _
    rw [show (count a j:ℝ)*(-b j) =
      ∑ _ ∈ univ.filter (fun i => a i=j), -b j by simp [count]]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  unfold blockMoment
  simp only [← exp_nat_mul,← exp_sum,← exp_add]
  rw [exp_le_exp,← e,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have s : (count a j:ℝ) ≤ (k j:ℝ) * ↑(count a j / k j) + k j := by
    exact_mod_cast (show count a j ≤ k j*(count a j/k j)+k j by
      have := Nat.div_add_mod (count a j) (k j)
      have := Nat.mod_lt (count a j) (hk j)
      omega)
  linarith [mul_le_mul_of_nonneg_right s (hb j).1,
    mul_le_mul_of_nonneg_right (hb j).2 (Nat.cast_nonneg (α:=ℝ) (k j))]

theorem group_bound (γ : ℝ) (prob b : J → ℝ) (k : J → ℕ)
    (hk : ∀ j, 0 < k j) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ γ)
    (hp : ∀ j, 0 ≤ prob j) (R : ℕ) :
    grouped prob b k R ≤ exp (∑ j, γ*k j) * (∑ j, prob j * exp (-b j))^R := by
  have e : (∑ j, prob j * exp (-b j))^R =
      ∑ a : Fin R → J, ∏ i, prob (a i) * exp (-b (a i)) := by
    simpa using Fintype.prod_sum (κ:=fun _ : Fin R => J)
      (fun _ j => prob j * exp (-b j))
  rw [e,mul_sum]
  apply sum_le_sum
  intro a _
  rw [Finset.prod_mul_distrib,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (floor_bound γ b k hk hb a)
    (prod_nonneg (fun _ _ => hp _))

/-- Rate is specified by achievable copy counts and exponential moments.
    The supremum need not be attained. -/
structure Rate (γ : ℝ) where
  attainable : ℕ → ℝ → Prop
  value : ℝ
  range : 0 ≤ value ∧ value ≤ γ
  upper : ∀ k m, 0 < k → attainable k m → exp (-(k:ℝ)*value) ≤ m
  approach : ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (b : ℝ),
    0 < k ∧ (0 ≤ b ∧ b ≤ γ) ∧ value-ε ≤ b ∧ attainable k (exp (-(k:ℝ)*b))

variable {γ : ℝ}

def Repeatable (x : Rate γ) (out : J → Rate γ) (prob : J → ℝ) (t : ℕ) :=
  ∀ (b : J → ℝ) (k : J → ℕ), (∀ j, 0 < k j) →
    (∀ j, (out j).attainable (k j) (exp (-(k j:ℝ)*b j))) →
    ∀ R : ℕ, 0 < R → x.attainable (t*R) (grouped prob b k R)

theorem records (x : Rate γ) (out : J → Rate γ) (prob : J → ℝ) (t : ℕ)
    (ht : 0 < t) (hp : ∀ j, 0 ≤ prob j) (law : ∑ j, prob j = 1)
    (run : Repeatable x out prob t) :
    -log (∑ j, prob j*exp (-(out j).value)) ≤ t*x.value := by
  let m := ∑ j, prob j*exp (-(out j).value)
  have pm : 0 < m := by
    have lo : exp (-γ) * (∑ j, prob j) ≤ m := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (out j).range.2)) (hp j)
    rw [law,mul_one] at lo
    exact (exp_pos _).trans_le lo
  by_contra! bad
  let ε := (-log m - t*x.value)/2
  have he : 0 < ε := by dsimp [ε,m]; linarith
  choose k b hk hb near can using fun j => (out j).approach ε he
  have limit : exp (-(t:ℝ)*x.value) ≤ ∑ j, prob j * exp (-b j) := by
    refine RankTransfer.remove_constant (U:=exp (∑ j, γ*k j))
      (sum_nonneg (fun j _ => mul_nonneg (hp _) (exp_pos _).le)) ?_
    intro R hR
    have l := x.upper _ _ (Nat.mul_pos ht hR) (run b k hk can R hR)
    rw [Nat.cast_mul,show -((t:ℝ)*R)*x.value=R*(-(t:ℝ)*x.value) by ring,exp_nat_mul] at l
    exact l.trans (group_bound γ prob b k hk hb hp R)
  have v : (∑ j, prob j * exp (-b j)) ≤ exp (ε+log m) := by
    rw [exp_add,exp_log pm]
    unfold m
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [near j])) (hp j)
  have l := exp_le_exp.mp (limit.trans v)
  unfold ε m at l
  linarith


theorem chord (a : ℝ) (ha : 0 ≤ a) (hle : a ≤ γ) :
    (1-exp (-γ))*a ≤ γ*(1-exp (-a)) := by
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a)).le
  have f := mul_le_mul_of_nonneg_right (add_one_le_exp (a-γ)) (exp_pos (-a)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at e
  rw [← exp_add,show a-γ + -a = -γ by ring] at f
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hle),mul_le_mul_of_nonneg_left f ha]

theorem mean_bound (x : Rate γ) (out : J → Rate γ) (prob : J → ℝ) (t : ℕ)
    (ht : 0 < t) (hp : ∀ j, 0 ≤ prob j) (law : ∑ j, prob j = 1)
    (run : Repeatable x out prob t) :
    (1-exp (-γ)) * (∑ j, prob j * (out j).value) ≤ γ * (t*x.value) := by
  let m := ∑ j, prob j*exp (-(out j).value)
  have pm : 0 < m := by
    have lo : exp (-γ) * (∑ j, prob j) ≤ m := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (out j).range.2)) (hp j)
    rw [law,mul_one] at lo
    exact (exp_pos _).trans_le lo
  have b := records x out prob t ht hp law run
  have h : 1-m ≤ t*x.value := by
    have v := log_le_sub_one_of_pos pm
    unfold m at *
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (x.range.1.trans x.range.2))
  rw [show 1-m=(∑ j, prob j)-(∑ j, prob j*exp (-(out j).value)) by rw [law],
    ← sum_sub_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  linarith [mul_le_mul_of_nonneg_left (chord _ (out j).range.1 (out j).range.2) (hp j)]

theorem regroup (x y : Rate γ) (k : ℕ) (hk : 0 < k)
    (h : ∀ n m, y.attainable n m → x.attainable (k*n) m) :
    y.value ≤ k*x.value := by
  by_contra! bad
  obtain ⟨n,b,hn,_,near,ok⟩ := y.approach ((y.value-k*x.value)/2) (by linarith)
  have e := exp_le_exp.mp (x.upper _ _ (Nat.mul_pos hk hn) (h _ _ ok))
  rw [Nat.cast_mul] at e
  have v : 0 < (n:ℝ) := by exact_mod_cast hn
  have : k*x.value < b := by linarith
  linarith [mul_lt_mul_of_pos_left this v]

/-- Amplification by tensor powers from a positive bound away from
    stabilizers. No quantitative compactness is presupposed near gap zero. -/
theorem amplify {S : Type*} (r : S → Rate γ) (alpha : S → ℝ) (pow : S → ℕ → S)
    (tensor : ∀ s k, 0 < k → alpha (pow s k) = alpha s ^ k)
    (can : ∀ s k, 0 < k → ∀ n m, (r (pow s k)).attainable n m →
      (r s).attainable (k*n) m)
    (η : ℝ) (large : ∀ s, alpha s ≤ 1/2 → η ≤ (r s).value)
    (s : S) (ha : 0 ≤ alpha s) (hb : alpha s ≤ 1) :
    η * (1-alpha s) ≤ (log 2+1) * (r s).value := by
  have ln2 : 0 < log 2 := log_pos (by norm_num)
  rcases hb.eq_or_lt with e|sm
  · rw [e,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (r s).range.1
  let g := 1-alpha s
  have hg : 0 < g := by dsimp [g]; linarith
  let k := ⌈log 2/g⌉₊
  have l : log 2 ≤ k*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have hk : 0 < k := by
    by_contra! bad
    have := Nat.eq_zero_of_le_zero bad
    simp [this] at l
    linarith
  have up : k*g ≤ log 2+1 := by
    have ub : (k:ℝ)<log 2/g+1 := Nat.ceil_lt_add_one (by positivity)
    have e := (lt_div_iff₀ hg).mp (show (k:ℝ)-1 < log 2/g by linarith)
    have : g ≤ 1 := by dsimp [g]; linarith
    linarith
  have hit : alpha (pow s k) ≤ 1/2 := by
    rw [tensor s k hk]
    have bound : alpha s ≤ exp (-g) := by
      simpa [g] using (one_sub_le_exp_neg g)
    refine (pow_le_pow_left₀ ha bound k).trans ?_
    rw [← exp_nat_mul]
    have eq : exp (-log 2) = 1/2 := by rw [exp_neg,exp_log (by norm_num)]; ring
    rw [← eq,exp_le_exp]
    linarith
  have low := (large _ hit).trans (regroup _ _ k hk (can s k hk))
  change η*g ≤ _
  linarith [mul_le_mul_of_nonneg_right low hg.le,
    mul_le_mul_of_nonneg_right up (r s).range.1]

end
end Yields

#print axioms Yields.records
#print axioms Yields.mean_bound
#print axioms Yields.amplify

