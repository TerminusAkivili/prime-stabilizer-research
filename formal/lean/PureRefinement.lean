/- Refining a discarded register on a branch with pure marginal. No
positivity assumption on individual cross terms is made. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace PureRefinement
open Complex
open scoped ComplexConjugate
noncomputable section

variable {ι κ : Type} [Fintype κ]

def density (v : κ → ι → ℂ) (i j : ι) :=
  ∑ a, v a i * conj (v a j)

theorem expansion (v : κ → ι → ℂ) (p : ι → ℂ) (i j : ι) :
    ((∑ a, normSq (p j*v a i - p i*v a j) : ℝ) : ℂ) =
      p j * conj (p j) * density v i i - p j * conj (p i) * density v i j
      - p i * conj (p j) * density v j i + p i * conj (p i) * density v j j := by
  simp only [density, Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [← Complex.mul_conj,map_sub,map_mul,map_mul]
  ring

theorem proportional (v : κ → ι → ℂ) (p : ι → ℂ) (weight : ℂ)
    (h : ∀ i j, density v i j = weight * p i * conj (p j)) (i j : ι) (a : κ) :
    p j * v a i = p i * v a j := by
  have z : (∑ b, normSq (p j*v b i - p i*v b j)) = 0 := by
    apply Complex.ofReal_injective
    rw [expansion,h,h,h,h,ofReal_zero]
    ring
  have f := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b (_ : b ∈ Finset.univ) => normSq_nonneg (p j*v b i - p i*v b j))).mp z
  exact sub_eq_zero.mp (normSq_eq_zero.mp (f a (Finset.mem_univ _)))

/-- Every measurement of the discarded system gives zero or the same ray. -/
theorem refine_pure (v : κ → ι → ℂ) (p : ι → ℂ) (weight : ℂ)
    (h : ∀ i j, density v i j = weight * p i * conj (p j))
    (hp : ∃ j, p j ≠ 0) :
    ∃ c : κ → ℂ, ∀ a i, v a i = c a * p i := by
  obtain ⟨j,hj⟩ := hp
  refine ⟨fun a => v a j / p j, ?_⟩
  intro a i
  apply mul_left_cancel₀ hj
  rw [proportional v p weight h i j a]
  rw [← mul_assoc,mul_div_cancel₀ _ hj,mul_comm]

#print axioms refine_pure
end
end PureRefinement
