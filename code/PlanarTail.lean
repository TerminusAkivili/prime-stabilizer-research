import PlanarLaw
open Real Finset
open scoped BigOperators
namespace Planar
noncomputable section
variable {m : ℕ} {ρ A s z E : ℝ} {X : Type} [Fintype X] {g : X → ℕ}

def tail (m : ℕ) (A s : ℝ) (j : ℕ) :=
  exp (-(m:ℝ)*penalty A s ((j:ℝ)/m))

def ErrorTest (ρ A s E : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ s ∧ s ≤ 1 ∧
  ∃ z : ℝ, 0 < z ∧ z < 1 ∧ E ≤ supportValue ρ A s z

theorem type_cost (hm : 0 < m) {j : ℕ} (hj : j ≤ m) (hp : 0 < ρ) (hp' : ρ < 1)
    (h : ErrorTest ρ A s E) :
    let f := (j:ℝ)/m
    tail m A s j ≤ exp (-(m:ℝ)*E) * ((f/ρ)^j*((1-f)/(1-ρ))^(m-j)) := by
  intro f
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hf : 0 ≤ f := by unfold f; positivity
  have hf' : f ≤ 1 := (div_le_one hmp).mpr (by exact_mod_cast hj)
  obtain ⟨ha,hs,hs',z,hz,hz',he⟩ := h
  have gap := he.trans (energy_tangent hp hp' ha hs hs' hz hz' hf hf')
  have nf : (m:ℝ)*f=j := mul_div_cancel₀ _ hmp.ne'
  have nf' : (m:ℝ)*(1-f) = (↑(m-j : ℕ):ℝ) := by rw [Nat.cast_sub hj]; linarith
  have hf₁ (h : 0 < j) : 0 < f/ρ := by unfold f; positivity
  have hf₂ (h : 0 < m-j) : 0 < (1-f)/(1-ρ) := by
    have : f < 1 := (div_lt_one hmp).mpr (by exact_mod_cast Nat.sub_pos_iff_lt.mp h)
    exact div_pos (sub_pos.mpr this) (sub_pos.mpr hp')
  rw [← avg_pow _ _ hf₁,← avg_pow _ _ hf₂,← exp_add,← exp_add,tail]
  apply exp_le_exp.mpr
  change -(m:ℝ) * penalty A s f ≤ _
  have eq : (m:ℝ)*rel ρ f = j*log (f/ρ)+(↑(m-j : ℕ):ℝ)*log ((1-f)/(1-ρ)) := by
    rw [rel,mul_add,← mul_assoc,← mul_assoc,nf,nf']
  linarith [mul_le_mul_of_nonneg_left gap hmp.le]

theorem BinLaw.discarded (law : BinLaw m ρ g)
    (hm : 0 < m) (hp : 0 < ρ) (hp' : ρ < 1) (h : ErrorTest ρ A s E) :
    (𝔼 x, tail m A s (g x)) ≤ ((m:ℝ)+1)*exp (-(m:ℝ)*E) := by
  let T := tail m A s
  let c := exp (-(m:ℝ)*E)
  have point (j : ℕ) (hj : j ∈ range (m+1)) :
      (𝔼 x, if g x=j then T j else 0) ≤ c := by
    let f := (j:ℝ)/m
    let a := f/ρ
    let b := (1-f)/(1-ρ)
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hf' : f ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hj')
    have ha : 0 ≤ a := by unfold a f; positivity
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr hp'.le)
    have hc : 0 < c := exp_pos _
    have q : ρ*a+(1-ρ)*b = 1 := by
      dsimp [a,b]
      rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ (sub_ne_zero.mpr hp'.ne')]
      ring
    calc
      _ ≤ 𝔼 x, c*(a^(g x)*b^(m-g x)) := by
        refine expect_le_expect (fun x _ => ?_)
        by_cases he : g x = j
        · rw [he,if_pos rfl]
          exact type_cost hm hj' hp hp' h
        · rw [if_neg he]
          positivity
      _ = c := by rw [← mul_expect,law.polynomial,q,one_pow,mul_one]
  have e (x : X) : T (g x) = ∑ j ∈ range (m+1), if g x=j then T j else 0 := by
    simp [Nat.lt_succ_of_le (law.upper x)]
  change (𝔼 x, T (g x)) ≤ _
  simp only [e,expect_sum_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    (sum_le_sum point)

end
end Planar
#print axioms Planar.BinLaw.discarded

