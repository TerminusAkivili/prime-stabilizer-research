/- Embedding test on adjoint pairs. A complex catalyst may have
   transcendental coordinates. Linear descent avoids embedding them. -/
import FieldSlack
import Mathlib.LinearAlgebra.Dual.Lemmas
open Module Finset ComplexConjugate
namespace AllOutcomes
noncomputable section
variable {K : Type} [Field K] [Algebra K ℂ] {I : Type} [Fintype I]

theorem descend (σ : K →+* ℂ) (c : I → ℂ) (nz : c ≠ 0) :
    ∃ v : I → ℂ, v ≠ 0 ∧ ∀ (A : I → I → K) (a : K),
      (∀ i, ∑ j, A i j • c j = a • c i) →
      ∀ i, ∑ j, σ (A i j) * v j = σ a * v i := by
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h; exact nz (funext h)
  obtain ⟨f,e⟩ := Module.Projective.exists_dual_eq_one K hi
  refine ⟨fun j => σ (f (c j)),?_,?_⟩
  · intro h
    have r : σ (f (c i))=0 := congrFun h i
    simp [e] at r
  · intro A a h j
    have q := congrArg f (h j)
    simp only [map_sum,map_smul,smul_eq_mul] at q
    simpa [map_sum,map_mul] using congrArg σ q

theorem compatible (σ : K →+* ℂ) (c : I → ℂ) (nz : c ≠ 0)
    (A B : I → I → K) (a b : K)
    (e : ∀ i, ∑ j, A i j • c j = a • c i)
    (f : ∀ i, ∑ j, B i j • c j = b • c i)
    (adj : ∀ i j, σ (B i j) = conj (σ (A j i))) :
    σ b = conj (σ a) := by
  obtain ⟨v,hv,step⟩ := descend σ c nz
  have pos : 0 < ∑ i, ‖v i‖^2 := by
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv (funext h)
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr hj) 2⟩
  have ne : (∑ i, conj (v i)*v i) ≠ 0 := by
    have hp : ((∑ i, ‖v i‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    simpa only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self] using hp
  apply mul_right_cancel₀ ne
  have left (i) : σ b*(conj (v i)*v i) = ∑ j, conj (v i)*(σ (B i j)*v j) := by
    rw [← mul_sum,step B b f,mul_left_comm]
  have right (j) : conj (σ a)*(conj (v j)*v j) =
      ∑ i, conj (σ (A j i)*v i)*v j := by
    rw [← sum_mul,← map_sum,step A a e,map_mul,mul_assoc]
  rw [mul_sum,mul_sum]
  simp only [left,right]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [adj,map_mul]
  ring

end
end AllOutcomes
#print axioms AllOutcomes.compatible

