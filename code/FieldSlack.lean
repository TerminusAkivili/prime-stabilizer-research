import PolynomialSquares
import CatalystHull
open Module Finset ComplexConjugate Polynomial
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
attribute [local instance] rational rat_tower
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem adjoint_eigen (T : End ℂ V) (c : V) (t : ℂ)
    (normal : IsStarNormal T) (e : T c = t • c) : star T c = conj t • c := by
  let d := star T c - conj t • c
  have comm := (isStarNormal_iff T).mp normal
  have h : T (star T c) = star T (T c) := LinearMap.congr_fun comm.eq.symm c
  have eig : T d = t • d := by
    dsimp [d]
    rw [map_sub,h,e,map_smul,map_smul,e,smul_sub,smul_comm (conj t)]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  change ⟪star T c - conj t • c,d⟫_ℂ = 0
  rw [inner_sub_left,LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,
    inner_smul_left,starRingEnd_self_apply,eig,inner_smul_right,sub_self]

theorem self_polynomial (A : End ℂ V) (h : star A = A) (q : Polynomial ℚ) :
    star (aeval A q) = aeval A q := by
  rw [aeval_eq_sum_range,star_sum]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℚ ℂ (End ℂ V),
    ← Algebra.smul_def,star_smul,star_pow,h]
  simp

omit [FiniteDimensional ℂ V] in
theorem polynomial_action (A : End ℂ V) (c : V) (t : ℂ) (e : A c=t • c)
    (q : Polynomial ℚ) : aeval A q c = aeval t q • c := by
  have pow (n : ℕ) : (A^n) c = (t^n) • c := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,End.mul_apply,e,map_smul,ih,smul_smul,pow_succ',mul_comm t]
  rw [aeval_eq_sum_range,aeval_eq_sum_range,LinearMap.sum_apply,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℚ ℂ (End ℂ V),
    ← Algebra.smul_def,LinearMap.smul_apply,pow,smul_smul,Algebra.smul_def]

variable {I : Type} [Fintype I]
def gram (T : I → End ℂ V) := ∑ i, star (T i)*T i

theorem gram_eigen (T : I → End ℂ V) (c : V) (t : I → ℂ)
    (normal : ∀ i, IsStarNormal (T i)) (e : ∀ i, T i c=t i • c) :
    gram T c = (∑ i, conj (t i)*t i) • c := by
  rw [gram,LinearMap.sum_apply,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [End.mul_apply,e,map_smul,adjoint_eigen _ _ _ (normal i) (e i),smul_smul,mul_comm]

/-- A joint success stack and an explicit class of failure maps. Every
    failure is a rational polynomial in the success Gram operator.
    Scaling and padding to a ring isometry are separate operations. -/
theorem complete_stack [Nontrivial V] (T : I → End ℂ V) (c : V) (t : I → ℂ)
    (normal : ∀ i, IsStarNormal (T i)) (e : ∀ i, T i c=t i • c)
    (alg : IsIntegral ℚ (gram T)) :
    ∃ (N : ℕ) (_ : 0 < N) (J : Type) (_ : Fintype J) (q : J → Polynomial ℚ),
    let F := fun j => aeval (gram T) (q j)
    gram T + gram F = (N : End ℂ V) ∧
    (∀ j, F j c = aeval (∑ i, conj (t i)*t i) (q j) • c) := by
  obtain ⟨N,pn,J,fj,q,eq⟩ := Slack.polynomial_squares (gram T) alg
  letI := fj
  have sa : star (gram T) = gram T := by simp [gram,star_sum]
  refine ⟨N,pn,J,fj,q,?_,fun j => polynomial_action _ _ _ (gram_eigen _ _ _ normal e) (q j)⟩
  change gram T + (∑ j, star (aeval (gram T) (q j)) * aeval (gram T) (q j)) = _
  simp only [self_polynomial _ sa,← sq,← eq,add_sub_cancel]

end
end AllOutcomes

#print axioms AllOutcomes.complete_stack

