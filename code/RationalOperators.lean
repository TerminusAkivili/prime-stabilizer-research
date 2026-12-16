import RationalProjection
open Module Finset ComplexConjugate Submodule
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
attribute [local instance] rational rat_tower
variable (K : Subfield ℂ) {ι : Type} [Fintype ι]
abbrev Space (ι : Type) := EuclideanSpace ℂ ι

variable (ι) in
def operators : Subalgebra ℚ (End ℂ (Space ι)) where
  carrier := {A | ∀ x, over K x → over K (A x)}
  zero_mem' := fun _ _ _ => K.zero_mem
  one_mem' := fun _ h => h
  mul_mem' := fun ha hb x h => ha _ (hb x h)
  add_mem' := fun ha hb x h i => K.add_mem (ha x h i) (hb x h i)
  algebraMap_mem' := by
    intro q x hx i
    rw [IsScalarTower.algebraMap_apply ℚ ℂ]
    change ((q:ℂ) * x i) ∈ K
    apply K.mul_mem _ (hx i)
    simp

theorem basic (i : ι) : over K (EuclideanSpace.basisFun ι ℂ i) := by
  classical
  intro j
  rw [EuclideanSpace.basisFun_apply]
  by_cases h : i=j
  · subst j; simp
  · simp [Ne.symm h]

def entries : operators K ι →ₗ[ℚ] (ι → ι → K) where
  toFun A i j := ⟨A.val (EuclideanSpace.basisFun ι ℂ j) i,A.property _ (basic K j) i⟩
  map_add' := by intros; rfl
  map_smul' := by
    intro q A
    funext i j
    apply Subtype.ext
    change (q • (A.val (EuclideanSpace.basisFun ι ℂ j) i) : ℂ) =
      (q • (⟨_,A.property _ (basic K j) i⟩ : K)).val
    simp [Algebra.smul_def]

theorem entries_injective : Function.Injective (entries K (ι:=ι)) := by
  intro A B eq
  apply Subtype.ext
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro j
  apply PiLp.ext
  intro i
  exact congrArg Subtype.val (congrFun (congrFun eq i) j)

theorem operator_integral [FiniteDimensional ℚ K] {A : End ℂ (Space ι)}
    (h : A ∈ operators K ι) : IsIntegral ℚ A := by
  letI : Module.Finite ℚ (operators K ι) :=
    Module.Finite.of_injective (entries K) (entries_injective K)
  obtain ⟨p,hp,he⟩ := IsIntegral.of_finite ℚ (⟨A,h⟩ : operators K ι)
  refine ⟨p,hp,?_⟩
  change Polynomial.aeval ((operators K ι).val ⟨A,h⟩) p = 0
  rw [Polynomial.aeval_algHom_apply]
  exact congrArg (operators K ι).val he

theorem adjoint_over (cc : ∀ a ∈ K, conj a ∈ K)
    {A : End ℂ (Space ι)} (h : A ∈ operators K ι) : star A ∈ operators K ι := by
  classical
  intro x hx i
  rw [LinearMap.star_eq_adjoint]
  have e := LinearMap.adjoint_inner_right A (EuclideanSpace.single i 1) x
  rw [EuclideanSpace.inner_single_left,map_one,one_mul,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct] at e
  rw [e]
  have v := basic K i
  rw [EuclideanSpace.basisFun_apply] at v
  exact K.sum_mem (fun j _ => K.mul_mem (hx j) (cc _ (h _ v j)))

theorem polynomial_over {A : End ℂ (Space ι)} (h : A ∈ operators K ι)
    (q : Polynomial ℚ) : Polynomial.aeval A q ∈ operators K ι := by
  rw [Polynomial.aeval_eq_sum_range]
  exact (operators K ι).sum_mem (fun i _ => (operators K ι).smul_mem
    ((operators K ι).pow_mem h i) _)

end
end AllOutcomes
