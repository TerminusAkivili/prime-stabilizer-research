/- The six evaluations of an arbitrary coordinate of a degree seven
projection imply a two-column factorization. No orbit list is used. -/
import SevenGame

namespace SevenLinear
open SevenGame Complex
noncomputable section

def F (a b : ℂ) := a*b*(a^4-b^4)

/-- Coefficient j is the corresponding coordinate of P D_j. -/
def column (c : ℕ → ℂ) (a b : ℂ) : ℂ :=
  a*(c 0*a^6 + c 2*a^4*b^2 + c 4*a^2*(b^2)^2 + c 6*(b^2)^3) +
  b*(c 1*a^6 + c 3*a^4*b^2 + c 5*a^2*(b^2)^2 + c 7*(b^2)^3)

def six (c : ℕ → ℂ) : Prop :=
  column c 1 0 = 0 ∧ column c 0 1 = 0 ∧
  column c 1 1 = 0 ∧ column c 1 (-1) = 0 ∧
  column c 1 I = 0 ∧ column c 1 (-I) = 0

theorem six_zeros {c : ℕ → ℂ} (h : six c) :
    c 0 = 0 ∧ c 7 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = -c 1 ∧ c 6 = -c 2 := by
  obtain ⟨h0,h7,p,m,q,n⟩ := h
  norm_num [column] at h0 h7
  norm_num [column,h0,h7,Complex.I_sq] at p m q n
  have a : c 2 + c 4 + c 6 = 0 := by linear_combination p/2 + m/2
  have b : c 1 + c 3 + c 5 = 0 := by linear_combination p/2 - m/2
  have d : -c 2 + c 4 - c 6 = 0 := by linear_combination q/2 + n/2
  have e : I * (c 1 - c 3 + c 5) = 0 := by linear_combination q/2 - n/2
  have f := (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero
  refine ⟨h0,h7,?_,?_,?_,?_⟩
  · linear_combination b/2 - f/2
  · linear_combination a/2 + d/2
  · linear_combination b/2 + f/2
  · linear_combination a/2 - d/2

theorem factorization {c : ℕ → ℂ} (h : six c) (a b : ℂ) :
    column c a b = F a b * (a*c 1 + b*c 2) := by
  obtain ⟨h0,h7,h3,h4,h5,h6⟩ := six_zeros h
  rw [column,h0,h7,h3,h4,h5,h6,F]
  ring

theorem F_zero (a b : ℂ) :
    F a b = 0 ↔ a = 0 ∨ b = 0 ∨ b = a ∨ b = -a ∨ b = I*a ∨ b = -I*a := by
  have h : F a b = -(a*b*(b-a)*(b+a)*(b-I*a)*(b-(-I*a))) := by
    unfold F
    linear_combination a^3*b*(a^2-b^2) * Complex.I_sq
  rw [h]
  simp only [neg_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]

theorem zero_invariant (a b : ℂ) (h : normSq a + normSq b = 1) :
    m3 a b = 0 ↔ a = 0 ∨ b = 0 ∨ b = a ∨ b = -a ∨ b = I*a ∨ b = -I*a := by
  rw [invariant a b h, ← F_zero]
  change 6*normSq (F a b) = 0 ↔ _
  simp

/-- Gram entries in real coordinates with the sign of the imaginary part
fixed by the order of the two columns. -/
def cross (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im
def area (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

theorem row_norm (a b x y : ℂ) :
    normSq (a*x+b*y) = normSq x * normSq a + normSq y * normSq b +
      2*cross x y*cross a b + 2*area x y*(-area a b) := by
  simp only [normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    cross, area]
  ring

def gram {ι : Type} (s : Finset ι) (c : ι → ℕ → ℂ) (m : M) : Prop :=
  (m.a:ℝ) = 16 * ∑ w ∈ s, normSq (c w 1) ∧
  (m.d:ℝ) = 16 * ∑ w ∈ s, normSq (c w 2) ∧
  (m.r:ℝ) = 16 * ∑ w ∈ s, cross (c w 1) (c w 2) ∧
  (m.i:ℝ) = 16 * ∑ w ∈ s, area (c w 1) (c w 2)

theorem born {ι : Type} {s : Finset ι} {c : ι → ℕ → ℂ} {m : M}
    (hz : ∀ w ∈ s, six (c w)) (hg : gram s c m) (a b : ℂ) :
    (∑ w ∈ s, normSq (column (c w) a b)) = factor a b * m.q a b / 16 := by
  obtain ⟨ha,hd,hr,hi⟩ := hg
  calc
    _ = normSq (F a b) * ∑ w ∈ s, normSq (a*c w 1+b*c w 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [factorization (hz w hw), map_mul]
    _ = _ := by
      simp_rw [row_norm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [M.q,ha,hd,hr,hi]
      change _ = normSq (F a b) * _ / 16
      unfold cross area
      ring

#print axioms born
#print axioms zero_invariant
end
end SevenLinear
