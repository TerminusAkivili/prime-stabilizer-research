import RationalOperators
open Module Finset ComplexConjugate Submodule
open scoped InnerProductSpace
namespace AllOutcomes
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1500000
noncomputable section
attribute [local instance] rational rat_tower
variable {ι : Type} [Fintype ι]

variable (W : Submodule ℂ (Space ι))
def extend (A : End ℂ W) : End ℂ (Space ι) :=
  W.subtype.comp (A.comp W.orthogonalProjection.toLinearMap)

theorem extend_adjoint (A : End ℂ W) :
    star (extend W A) = extend W (LinearMap.adjoint (𝕜:=ℂ) (E:=W) (F:=W) A) := by
  rw [LinearMap.star_eq_adjoint,eq_comm]
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪(LinearMap.adjoint (𝕜:=ℂ) (E:=W) (F:=W) A (W.orthogonalProjection x)).val,y⟫_ℂ =
    ⟪x,(A (W.orthogonalProjection y)).val⟫_ℂ
  rw [← inner_orthogonalProjection_eq_of_mem_left,← inner_orthogonalProjection_eq_of_mem_right,
    LinearMap.adjoint_inner_left]

theorem extend_mul (A B : End ℂ W) : extend W A * extend W B = extend W (A*B) := by
  apply LinearMap.ext
  intro x
  change (A (W.orthogonalProjection (B (W.orthogonalProjection x)).val)).val =
    (A (B (W.orthogonalProjection x))).val
  rw [orthogonalProjection_mem_subspace_eq_self]

theorem commute_adjoint {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (A : End ℂ V) (h : Normal A) :
    LinearMap.adjoint A * A = A * LinearMap.adjoint A := by
  rw [← LinearMap.star_eq_adjoint]
  exact ((isStarNormal_iff _).mp h).eq

theorem extend_normal {A : End ℂ W} (h : Normal (V:=W) A) :
    IsStarNormal (extend W A) := by
  apply (isStarNormal_iff _).mpr
  rw [extend_adjoint]
  exact show extend W (LinearMap.adjoint (𝕜:=ℂ) (E:=W) (F:=W) A)*extend W A = extend W A*extend W (LinearMap.adjoint (𝕜:=ℂ) (E:=W) (F:=W) A) from by
    rw [extend_mul,extend_mul,commute_adjoint (V:=W) A h]

variable (K : Subfield ℂ) (c : ι → ℂ)
def vector : Space ι := WithLp.toLp 2 c
def operator (z : Multiplier K c) := extend (hull K c) (rep K c z)

theorem operator_mem (cc : ∀ a ∈ K, conj a ∈ K)
    (z : Multiplier K c) : operator K c z ∈ operators K ι := by
  intro x hx i
  change (∑ j, row K c z i j • ((hull K c).starProjection x) j) ∈ K
  exact K.sum_mem (fun j _ =>
    K.mul_mem (row K c z i j).property (projected K c cc hx j))

theorem eigen (z : Multiplier K c) :
    operator K c z (vector c) = z.val • vector c := by
  let v : hull K c := ⟨vector c,LinearMap.id,fun _ => rfl⟩
  change (rep K c z ((hull K c).orthogonalProjection v.val)).val = z.val • vector c
  rw [orthogonalProjection_mem_subspace_eq_self]
  exact PiLp.ext (fun i => row_spec K c z i)

theorem columns {A : End ℂ (Space ι)} (h : A ∈ operators K ι)
    (x : Space ι) (i : ι) :
    ∑ j, (entries K ⟨A,h⟩ i j) • x j = A x i := by
  let b := EuclideanSpace.basisFun ι ℂ
  have e : ∑ j, x j • b j=x := by
    simpa [b] using (EuclideanSpace.basisFun ι ℂ).sum_repr x
  have t := congrArg (fun y => (A y).ofLp i) e
  simp only [map_sum,map_smul,WithLp.ofLp_sum,sum_apply] at t
  refine Eq.trans ?_ t
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

end
end AllOutcomes
