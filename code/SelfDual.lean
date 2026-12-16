import FourthBound
open Chirp PrimeFourier Finset ComplexConjugate
namespace PauliMoment
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {V J : Type} [AddCommGroup V] [Fintype V] [Fintype J]

/-- Mixed correlation from the self-duality of pure Pauli intensities.
    The direction convention is irrelevant for a real self-dual array. -/
theorem mixed (D : ℝ) (hd : 0 < D) (b : V → ℝ) (χ : V → V → ℂ)
    (char : ∀ v x y, χ v (x+y) = χ v x * χ v y)
    (dual : ∀ v, ∑ u, χ v u * (b u : ℂ) = D * (b v : ℂ))
    (skew : ∀ u v, χ u v = conj (χ v u)) (h : V) :
    ((∑ u, b u * b (u+h) : ℝ) : ℂ) = ∑ v, χ v h * ((b v:ℂ)^2) := by
  have pos : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have flip (u : V) : ∑ v, χ v u * (b v:ℂ) = D * (b u : ℂ) := by
    simpa only [map_sum,map_mul,Complex.conj_ofReal,← skew] using congrArg conj (dual u)
  apply mul_left_cancel₀ pos
  rw [Complex.ofReal_sum,mul_sum,mul_sum]
  simp only [Complex.ofReal_mul,mul_left_comm (D:ℂ) (b _ : ℂ),← flip ( _ + h),char,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  calc
    _ = (∑ u, χ v u * (b u:ℂ)) * (χ v h * (b v:ℂ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [dual]; ring

theorem subgroup_pair (D : ℝ) (hd : 0 < D) (b : V → ℝ) (χ : V → V → ℂ)
    (char : ∀ v x y, χ v (x+y) = χ v x * χ v y)
    (dual : ∀ v, ∑ u, χ v u * (b u : ℂ) = D * (b v : ℂ))
    (skew : ∀ u v, χ u v = conj (χ v u)) (j : J → V) (w : V → ℝ)
    (cut : ∀ v, 1 + ∑ i, χ v (j i) = (Fintype.card J + 1:ℂ)*w v)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ 1) (hw : ∀ v, 0 ≤ w v) :
    (∑ i, ∑ u, b u * b (u+j i)) ≤
      ((Fintype.card J:ℝ)+1) * ∑ v, w v*b v := by
  have e : (∑ i, ∑ u, b u * b (u+j i)) + ∑ v, b v ^ 2 =
      ((Fintype.card J:ℝ)+1) * ∑ v, w v * (b v)^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_sum]
    simp only [mixed D hd b χ char dual skew]
    rw [sum_comm,Complex.ofReal_sum,← sum_add_distrib,Complex.ofReal_mul,
      Complex.ofReal_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro v _
    simp only [← sum_mul,Complex.ofReal_pow,Complex.ofReal_mul,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,← mul_assoc,← cut]
    ring
  refine (le_add_of_nonneg_right (sum_nonneg (s:=univ) (fun v _ => sq_nonneg (b v)))).trans ?_
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (by nlinarith [(hb v).1,(hb v).2]) (hw v)

end
end PauliMoment

