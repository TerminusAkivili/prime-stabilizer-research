/- Root-count part of the corrupted five-gate program, with no
   enumeration of primes. The two Boolean flags select a zero shift
   or a uniformly distributed nonzero shift, before division by the
   sizes of their sets. -/
import Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open PrimeWitness Finset ComplexConjugate

namespace RootMoments
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def weight (x : F) : ℤ := (roots x)^2

theorem total (odd : ringChar F ≠ 2) :
    ∑ x : F, weight x = 2 * (Fintype.card F : ℤ) - 1 := by
  have e (x : F) : weight x = (2 + 2*quadraticChar F x) -
      (if x = 0 then 1 else 0) := by
    rw [weight,roots_formula odd]
    by_cases hx : x=0
    · simp [hx]
    · rw [if_neg hx]
      linear_combination quadraticChar_sq_one hx
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, quadraticChar_sum_zero odd]
  simp
  ring

theorem weight_zero (odd : ringChar F ≠ 2) : weight (0:F) = 1 := by
  simp [weight,roots_formula odd]

theorem complementary (odd : ringChar F ≠ 2) {d z : F}
    (hd : ¬ IsSquare d) (hz : z ≠ 0) : weight z + weight (d*z) = 4 := by
  simp only [weight,roots_formula odd,map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  rcases quadraticChar_dichotomy hz with h|h <;> norm_num [h]

def arg (d z δ b : F) : F := (1+(d-1)*b)*z + δ

def count (d z δ ε : F) : ℤ :=
  ∑ b, if b^2 - b = ε then weight (arg d z δ b) else 0

theorem count_zero (d z δ : F) : count d z δ 0 = weight (z+δ) + weight (d*z+δ) := by
  have H (b : F) (v : ℤ) :
      (if b^2-b = 0 then v else 0) = (if b=0 then v else 0) +
        (if b=1 then v else 0) := by
    simp only [show b^2-b=b*(b-1) by ring, mul_eq_zero, sub_eq_zero]
    by_cases h : b=0
    · simp [h]
    · simp [h]
  simp only [count,H,sum_add_distrib]
  simp [arg]

theorem count_sum (d z δ : F) :
    ∑ ε, count d z δ ε = ∑ b, weight (arg d z δ b) := by
  unfold count
  rw [sum_comm]
  simp

theorem count_sum_nz (odd : ringChar F ≠ 2) {d z : F}
    (hd : ¬ IsSquare d) (hz : z ≠ 0) (δ : F) :
    ∑ ε, count d z δ ε = 2*(Fintype.card F : ℤ) - 1 := by
  have h : d ≠ 1 := by
    rintro rfl
    exact hd IsSquare.one
  rw [count_sum,←total odd]
  let e := (Equiv.mulLeft₀ ((d-1)*z) (mul_ne_zero (sub_ne_zero.mpr h) hz)).trans
    (Equiv.addRight (z+δ))
  refine Fintype.sum_equiv e _ _ ?_
  intro b
  apply congrArg weight
  simp [e,arg]
  ring

theorem count_sum_zero (d δ : F) :
    ∑ ε, count d 0 δ ε = (Fintype.card F : ℤ) * weight δ := by
  rw [count_sum]
  simp [arg]

theorem count_zero_sum (odd : ringChar F ≠ 2) (d z : F) :
    ∑ δ, count d z δ 0 = 2*(2*(Fintype.card F : ℤ)-1) := by
  simp only [count_zero,sum_add_distrib]
  have h (v : F) : ∑ δ, weight (v+δ) = 2*(Fintype.card F : ℤ)-1 := by
    rw [← total odd]
    exact Equiv.sum_comp (Equiv.addLeft v) weight
  rw [h,h]
  ring

def pool (F : Type*) [Field F] [Fintype F] [DecidableEq F] (shift : Bool) : Finset F :=
  if shift then univ.erase 0 else {0}

theorem card_pool (flag : Bool) :
    ((pool F flag).card : ℤ) =
      if flag then (Fintype.card F : ℤ)-1 else 1 := by
  cases flag
  · simp [pool]
  · have h : 1 ≤ Fintype.card F := Fintype.card_pos
    simp [pool,card_erase_of_mem,Nat.cast_sub h]

theorem sum_nonzero {α : Type*} [Field α] [Fintype α] [DecidableEq α] (f : α → ℤ) :
    ∑ v ∈ pool α true, f v = (∑ v, f v) - f 0 := by
  exact eq_sub_of_add_eq (sum_erase_add univ f (mem_univ (0 : α)))


theorem summed_weights (odd : ringChar F ≠ 2) (q : Bool) :
    ∑ δ ∈ pool F q, weight δ ≤ 2 * ((pool F q).card:ℤ) := by
  cases q
  · simp [pool,weight_zero odd]
  · rw [sum_nonzero,total odd,weight_zero odd,card_pool]
    norm_num
    linarith

theorem bound (odd : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d)
    (z : F) (mark shift : Bool) :
    (∑ δ ∈ pool F shift, ∑ ε ∈ pool F mark, count d z δ ε) ≤
       (if mark then (2:ℤ) else 4) * (pool F shift).card * (pool F mark).card := by
  have hp : (2:ℤ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  have hc : 0 ≤ ((pool F shift).card:ℤ) := by positivity
  have hp' := summed_weights odd shift
  by_cases hz : z = 0
  · subst z
    have h0 (δ : F) : count d 0 δ 0 = 2 * weight δ := by
      rw [count_zero]
      simp
      ring
    cases mark
    · simp only [Bool.false_eq_true,↓reduceIte,
        show pool F false = {0} from rfl,sum_singleton,h0,←mul_sum,card_singleton,Nat.cast_one]
      linarith
    · have E (δ : F) : ∑ ε ∈ pool F true, count d 0 δ ε =
          ((Fintype.card F:ℤ) - 2)*weight δ := by
        rw [sum_nonzero,count_sum_zero,h0]
        ring
      simp only [E,←mul_sum,↓reduceIte]
      rw [card_pool (F:=F) true]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hp)]
  · have base : count d z 0 0 = 4 := by simpa [count_zero] using complementary odd hd hz
    have ct : ∑ δ ∈ pool F true, count d z δ 0 = 2*(2*(Fintype.card F:ℤ)-1)-4 := by
      rw [sum_nonzero (fun δ => count d z δ 0),count_zero_sum odd,base]
    cases mark
    · cases shift
      · simp [pool,base]
      · simp only [show pool F false = {0} from rfl,sum_singleton,ct,
          card_pool,card_singleton,Nat.cast_one]
        norm_num
        linarith
    · have H (δ : F) : ∑ ε ∈ pool F true, count d z δ ε =
          2*(Fintype.card F:ℤ) - 1 - count d z δ 0 := by
        rw [sum_nonzero,count_sum_nz odd hd hz]
      cases shift
      · simp only [show pool F false = {0} from rfl,sum_singleton,H,base,
          card_singleton,Nat.cast_one,card_pool]
        norm_num
        linarith
      · simp only [H,sum_sub_distrib,ct,sum_const,nsmul_eq_mul,card_pool,↓reduceIte]
        nlinarith

end
end RootMoments
