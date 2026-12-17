import PlanarTangent
import Mathlib.Algebra.Order.BigOperators.Expect
open Finset Real
open scoped BigOperators
namespace Planar
noncomputable section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem avg_pair {M : Type} [AddCommMonoid M] [Module ℚ≥0 M] (f : X × Y → M) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

theorem avg_prod [DecidableEq I] (f : I → X → ℝ) :
    (𝔼 x : I → X, ∏ i, f i (x i)) = ∏ i, 𝔼 z, f i z := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Nat.cast_pow,
    prod_div_distrib,prod_const,card_univ,Fintype.prod_sum (κ:=fun _ : I => X) f]

theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) : (𝔼 x, f (e x)) = 𝔼 y, f y :=
  Fintype.expect_equiv e _ _ (fun _ => rfl)

theorem avg_le_iff [Nonempty X] {f : X → ℝ} {b : ℝ} :
    (𝔼 x, f x) ≤ b ↔ ∑ x, f x ≤ (Fintype.card X:ℝ)*b := by
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),mul_comm b]

theorem avg_pow (x : ℝ) (n : ℕ) (nz : 0 < n → 0 < x) :
    exp ((n:ℝ)*log x) = x^n := by
  by_cases h : 0 < n
  · rw [exp_nat_mul,exp_log (nz h)]
  · simp [Nat.eq_zero_of_not_pos h]

variable {m : ℕ} {ρ : ℝ}

structure BinLaw (m : ℕ) (ρ : ℝ) (g : X → ℕ) : Prop where
  upper : ∀ x, g x ≤ m
  polynomial : ∀ a b : ℝ, (𝔼 x, a^(g x)*b^(m-g x)) = (ρ*a+(1-ρ)*b)^m

def useful (P : X → Prop) [DecidablePred P] (x : I → X) :=
  univ.filter (fun i => P (x i))

theorem independent [Nonempty X] (P : X → Prop) [DecidablePred P]
    (prob : (𝔼 x, if P x then (1:ℝ) else 0) = ρ) :
    BinLaw m ρ (fun f : Fin m → X => (useful P f).card) := by
  constructor
  · intro f
    simpa using card_filter_le (s:=univ) (fun i => P (f i))
  · intro a b
    have e (f : Fin m → X) :
        a^(useful P f).card*b^(m-(useful P f).card) =
          ∏ i, if P (f i) then a else b := by
      rw [prod_ite (fun _ => a) (fun _ => b),prod_const,prod_const]
      have e' := card_filter_add_card_filter_not (s:=univ) (fun i => P (f i))
      rw [card_univ,Fintype.card_fin] at e'
      unfold useful
      congr 2
      omega
    have r : (𝔼 t, if P t then a else b) = ρ*a+(1-ρ)*b := by
      have e' (t : X) : (if P t then a else b) =
          (if P t then (1:ℝ) else 0)*(a-b)+b := by split <;> ring
      simp only [e',expect_add_distrib,← expect_mul,prob,Fintype.expect_const]
      ring
    simp only [e]
    rw [avg_prod (fun (_ : Fin m) (x : X) => if P x then a else b)]
    simp [r]

def decay (ρ d : ℝ) := -log (ρ*exp (-d)+(1-ρ))

theorem BinLaw.price {g : X → ℕ} (law : BinLaw m ρ g)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (d : ℝ) :
    (𝔼 x, exp (-d*g x)) = exp (-(m:ℝ)*decay ρ d) := by
  have e (x) : exp (-d*g x) = exp (-d)^g x*(1:ℝ)^(m-g x) := by
    rw [mul_comm,exp_nat_mul,one_pow,mul_one]
  simp only [e,law.polynomial,mul_one,decay,neg_mul_neg,exp_nat_mul,
    exp_log (add_pos (mul_pos hρ (exp_pos _)) (sub_pos.mpr hρ'))]

end
end Planar
#print axioms Planar.independent

