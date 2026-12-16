import FieldReturn
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace
namespace AllOutcomes
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {J : Type} [Fintype J]

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

local instance rational : Algebra ℚ (End ℂ V) := Algebra.compHom _ (algebraMap ℚ ℂ)
local instance rat_tower : IsScalarTower ℚ ℂ (End ℂ V) :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional ℂ V] in
theorem diagonalizable (φ : L →ₐ[ℚ] End ℂ V) (a : L) : (φ a).IsSemisimple := by
  have ea := (minpoly.irreducible (IsIntegral.of_finite ℚ a)).separable
  apply isSemisimple_of_squarefree_aeval_eq_zero
    (ea.map (f:=algebraMap ℚ ℂ)).squarefree
  rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]

def joint (A : J → End ℂ V) (values : J → ℂ) : Submodule ℂ V :=
  ⨅ j, (A j).eigenspace (values j)

omit [Fintype J] [FiniteDimensional ℂ V] in
theorem joint_eval {A : J → End ℂ V} {values : J → ℂ} {x : V}
    (hx : x ∈ joint A values) (i : J) : A i x = values i • x :=
  mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx i)

omit [Fintype J] in
theorem exhaust (φ : L →ₐ[ℚ] End ℂ V) (a : J → L) :
    ⨆ values, joint (fun i => φ (a i)) values = ⊤ := by
  let A i := φ (a i)
  have h : Pairwise (fun i j => Commute (A i) (A j)) := by
    intro i j _
    exact (Commute.all (a i) (a j)).map φ
  have e := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    A h (fun i => iSup_maxGenEigenspace_eq_top (A i))
  have eq (j : J) (z : ℂ) : (A j).maxGenEigenspace z = (A j).eigenspace z :=
    (isFinitelySemisimple_iff_isSemisimple.mpr (diagonalizable φ (a j))).maxGenEigenspace_eq_eigenspace z
  simp only [eq] at e
  exact e

def Complete (A : J → End ℂ V) (w : J → ℝ) :=
  ∀ x y : V, ⟪x,y⟫_ℂ = ∑ j, (w j:ℂ) * ⟪A j x,A j y⟫_ℂ

variable {A : J → End ℂ V} {w : J → ℝ} {u v : V} {α β : J → ℂ}

omit [FiniteDimensional ℂ V] in
theorem overlap (h : Complete A w)
    (hu : u ∈ joint A α) (hv : v ∈ joint A β) (nz : ⟪u,v⟫_ℂ ≠ 0) :
    ∑ j, (w j:ℂ)*(conj (α j)*β j) = 1 := by
  apply mul_right_cancel₀ nz
  rw [one_mul,sum_mul]
  nth_rw 2 [h u v]
  apply sum_congr rfl
  intro j _
  rw [joint_eval hu,joint_eval hv,inner_smul_left,inner_smul_right]
  ring

omit [FiniteDimensional ℂ V] in
theorem separate (h : Complete A w) (pos : ∀ j, 0 < w j)
    (hu : u ∈ joint A α) (hv : v ∈ joint A β) (nz : ⟪u,v⟫_ℂ ≠ 0) :
    α = β := by
  have un : u ≠ 0 := by rintro rfl; simp at nz
  have vn : v ≠ 0 := by rintro rfl; simp at nz
  have vu : ⟪v,u⟫_ℂ ≠ 0 := by intro e; apply nz; rw [← inner_conj_symm,e,map_zero]
  have norm : ∑ j, w j * ‖α j-β j‖^2 = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_zero]
    calc
      _ = (∑ j, (w j:ℂ)*(conj (α j)*α j)) - (∑ j, (w j:ℂ)*(conj (α j)*β j)) -
          (∑ j, (w j:ℂ)*(conj (β j)*α j)) + (∑ j, (w j:ℂ)*(conj (β j)*β j)) := by
        simp only [← sum_sub_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [map_sub]
        ring
      _ = 0 := by
        rw [overlap h hu hu (inner_self_ne_zero.mpr un),overlap h hu hv nz,
          overlap h hv hu vu,overlap h hv hv (inner_self_ne_zero.mpr vn)]
        ring
  funext i
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (pos j).le
    (sq_nonneg ‖α j-β j‖))).mp norm i (mem_univ _)
  simpa [sub_eq_zero] using (mul_eq_zero.mp e).resolve_left (pos i).ne'


variable (φ : L →ₐ[ℚ] End ℂ V) (a : J → L) (i j : J) (hj : a j ≠ 0)
include hj

omit [Fintype J] [FiniteDimensional ℂ V] [FiniteDimensional ℚ L] in
theorem ratio_on_joint (hu : u ∈ joint (fun k => φ (a k)) α) :
    φ (a i / a j) u = (α i / α j) • u := by
  by_cases h : u = 0
  · simp [h]
  have ne : α j ≠ 0 := by
    intro h0
    apply h
    calc
      _ = (φ ((a j)⁻¹) * φ (a j)) u := by rw [← map_mul,inv_mul_cancel₀ hj,map_one]; rfl
      _ = 0 := by rw [Module.End.mul_apply,joint_eval hu,h0,zero_smul,map_zero]
  apply smul_right_injective V ne
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ ne,← map_smul,← joint_eval hu,
    ← Module.End.mul_apply,← map_mul,div_mul_cancel₀ _ hj,joint_eval hu]

theorem adjoint_on_joint (law : Complete (fun k => φ (a k)) w) (pos : ∀ k, 0 < w k)
    (hu : u ∈ joint (fun k => φ (a k)) α) :
    LinearMap.adjoint (φ (a i / a j)) u = conj (α i / α j) • u := by
  apply ext_inner_right ℂ
  intro y
  have hy : y ∈ ⨆ β, joint (fun k => φ (a k)) β := by rw [exhaust]; trivial
  refine Submodule.iSup_induction (motive:=fun v => ⟪LinearMap.adjoint (φ (a i / a j)) u,v⟫_ℂ = ⟪conj (α i / α j) • u,v⟫_ℂ) _ hy ?_ (by simp) ?_
  · intro β v hv
    rw [LinearMap.adjoint_inner_left,ratio_on_joint φ a i j hj hv,
      inner_smul_right,inner_smul_left,starRingEnd_self_apply]
    by_cases h : ⟪u,v⟫_ℂ = 0
    · simp [h]
    · rw [separate law pos hu hv h]
  · intro y z h k
    rw [inner_add_right,inner_add_right,h,k]

/-- Necessity on the catalyst's rational hull, with arbitrary positive
    Kraus weights. Completeness is used on the entire family of outcomes. -/
theorem normal_ratio (law : Complete (fun k => φ (a k)) w) (pos : ∀ k, 0 < w k) :
    IsStarNormal (φ (a i / a j)) := by
  rw [isStarNormal_iff,LinearMap.star_eq_adjoint,Commute,SemiconjBy]
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ β, joint (fun k => φ (a k)) β := by rw [exhaust]; trivial
  refine Submodule.iSup_induction (motive:=fun v => (LinearMap.adjoint (φ (a i / a j)) * φ (a i / a j)) v = (φ (a i / a j) * LinearMap.adjoint (φ (a i / a j))) v) _ hx ?_ (by simp) ?_
  · intro β v hv
    rw [Module.End.mul_apply,Module.End.mul_apply,ratio_on_joint φ a i j hj hv,
      adjoint_on_joint φ a i j hj law pos hv,map_smul,map_smul,
      ratio_on_joint φ a i j hj hv,adjoint_on_joint φ a i j hj law pos hv,smul_comm]
  · intro y z h k
    rw [map_add,map_add,h,k]

end
end AllOutcomes
#print axioms AllOutcomes.normal_ratio

