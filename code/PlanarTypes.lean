import PlanarLaw
import Mathlib.GroupTheory.Perm.DomMulAct
open Real Finset
open scoped BigOperators
namespace Planar
noncomputable section

private theorem factor_step (n : ℕ) :
    (n:ℝ)^(n+1)*exp 1 ≤ ((n:ℝ)+1)^(n+1) := by
  let v := (n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  have b : (n:ℝ) ≤ v*exp (-1/v) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-1/v)) hv.le
    rw [mul_add,mul_div_cancel₀ _ hv.ne',mul_one] at h
    unfold v at h ⊢
    linarith
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) b (n+1)) (exp_pos 1).le
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,Nat.cast_succ,
    show ((n:ℝ)+1)*(-1/v)+1 = 0 by change v*(-1/v)+1=0; rw [mul_div_cancel₀ _ hv.ne']; ring,
    exp_zero,mul_one] at h
  exact h

private theorem fact_est (n : ℕ) (hn : 0 < n) :
    (n.factorial:ℝ)*exp n ≤ exp 1*(n:ℝ)*(n:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,exp_add]
    calc
      _ = ((n:ℝ)+1)*((n.factorial:ℝ)*exp n)*exp 1 := by ring
      _ ≤ ((n:ℝ)+1)*(exp 1*(n:ℝ)*(n:ℝ)^n)*exp 1 := by gcongr
      _ = exp 1*((n:ℝ)+1)*((n:ℝ)^(n+1)*exp 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (factor_step n) (by positivity)

theorem count_bound {k n : ℕ} (hk : k ≤ n) :
    (k.factorial:ℝ)*exp k ≤ (exp 1*((n:ℝ)+1))*(k:ℝ)^k := by
  rcases eq_zero_or_pos k with rfl|h
  · simp only [Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,exp_zero,pow_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (by simp)
  · apply (fact_est k h).trans
    have he : (k:ℝ) ≤ (n:ℝ)+1 := by
      exact (show (k:ℝ) ≤ n by exact_mod_cast hk).trans (le_add_of_nonneg_right zero_le_one)
    gcongr

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def multiplicity (T : I → K) (k : K) := Fintype.card {i // T i = k}

omit [DecidableEq I] in
theorem frequency_sum (T : I → K) : ∑ k, (multiplicity T k:ℝ) = Fintype.card I := by
  simpa [multiplicity] using Fintype.sum_fiberwise T (fun _ => (1:ℝ))

omit [DecidableEq I] in
theorem frequency_prod (T : I → K) :
    ∏ i, (multiplicity T (T i):ℝ) = ∏ k, (multiplicity T k:ℝ)^multiplicity T k := by
  rw [← Fintype.prod_fiberwise T (fun i => (multiplicity T (T i):ℝ))]
  refine prod_congr rfl (fun k _ => ?_)
  have e (x : {i // T i = k}) : (multiplicity T (T ↑x):ℝ) = multiplicity T k := by
    rw [x.property]
  simp only [e,prod_const,card_univ]
  rfl

def prefactor (n r : ℕ) := (exp 1*((n:ℝ)+1))^r

theorem mass_bound (T : I → K) :
    (Fintype.card {g : Equiv.Perm I // T ∘ g = T}:ℝ) * (Fintype.card I:ℝ)^Fintype.card I ≤
    prefactor (Fintype.card I) (Fintype.card K) *
      (Fintype.card (Equiv.Perm I):ℝ) * ∏ i, (multiplicity T (T i):ℝ) := by
  let n := Fintype.card I
  let m := multiplicity T
  have bb (k : K) (_ : k ∈ univ) :
      ((m k).factorial:ℝ)*exp (m k) ≤ (exp 1*((n:ℝ)+1))*(m k:ℝ)^(m k) :=
    count_bound (Fintype.card_subtype_le _)
  have bound := prod_le_prod (fun k _ => by positivity) bb
  rw [prod_mul_distrib,prod_mul_distrib,← Real.exp_sum,prod_const,card_univ,
    show (∑ k, (m k:ℝ)) = n from frequency_sum T] at bound
  have fn : (n:ℝ)^n ≤ exp n * (n.factorial:ℝ) :=
    (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ (Nat.cast_nonneg _) n)
  rw [DomMulAct.stabilizer_card,Nat.cast_prod,Fintype.card_perm,frequency_prod]
  change (∏ k, ((m k).factorial:ℝ)) * (n:ℝ)^n ≤ (exp 1*((n:ℝ)+1))^(Fintype.card K)
    * (n.factorial:ℝ) * ∏ k, (m k:ℝ)^(m k)
  apply (mul_le_mul_of_nonneg_left fn (by positivity : 0 ≤ ∏ k, ((m k).factorial:ℝ))).trans
  rw [← mul_assoc,mul_right_comm _ (n.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

end
end Planar
#print axioms Planar.mass_bound

