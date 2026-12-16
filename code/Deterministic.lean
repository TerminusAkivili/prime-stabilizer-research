/- Exact return on density matrices and algebra of isometry completion.
   D is the base ring with p inverted. R is a finite D-algebra, for
   instance D adjoined a cyclotomic root. The catalyst is not required
   to have algebraic coordinates. -/
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
open Submodule Matrix ComplexConjugate

namespace Deterministic
noncomputable section

section Integrality
variable (D R : Type*) [CommRing D] [CommRing R]
  [Algebra D R] [Algebra R ℂ] [Algebra D ℂ] [IsScalarTower D R ℂ]
  [Module.Finite D R] {ι κ : Type*} [Fintype ι]

def density (ψ : ι → ℂ) (b : ι × ι) : ℂ := ψ b.1 * conj (ψ b.2)

/-- Coefficients of a linear map on density matrices after plugging in
    the free ancillas. No normalization by measurement weights occurs.
    Its output is the uncorrelated pair of target and returned catalyst. -/
def ProductReturn (c : ι → ℂ) (ψ : κ → ℂ) : Prop :=
  ∃ A : κ × κ → ι × ι → ι × ι → R,
    ∀ a b, ∑ j, A a b j • density c j = density ψ a * density c b

theorem entry_integral (v : ι → ℂ) (hn : v ≠ 0) (z : ℂ)
    (rows : ∀ i, ∃ A : ι → R, ∑ j, A j • v j = z * v i) :
    IsIntegral D z := by
  let N := span R (Set.range v)
  have fg : N.FG := fg_span (Set.finite_range v)
  have nb : N.restrictScalars D ≠ ⊥ := by
    intro e
    apply hn
    funext i
    have h : v i ∈ N.restrictScalars D := subset_span (Set.mem_range_self i)
    rw [e,mem_bot] at h
    exact h
  refine isIntegral_of_smul_mem_submodule (N.restrictScalars D) nb
    (fg.restrictScalars) z ?_
  intro x hx
  change x ∈ span R (Set.range v) at hx
  change z * x ∈ N
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact (mem_span_range_iff_exists_fun R).mpr (rows i)
  | zero => simp
  | add x y _ _ h k => rw [mul_add]; exact N.add_mem h k
  | smul a x _ h => rw [mul_smul_comm]; exact N.smul_mem a h

theorem product_integral (c : ι → ℂ) (hc : c ≠ 0) (ψ : κ → ℂ)
    (H : ProductReturn R c ψ) (a : κ × κ) : IsIntegral D (density ψ a) := by
  have hden : density c ≠ 0 := by
    intro e
    apply hc
    funext i
    have hi := congrFun e (i,i)
    simpa [density] using hi
  obtain ⟨A,hA⟩ := H
  exact entry_integral D R (density c) hden (density ψ a)
    (fun i => ⟨A a i,hA a i⟩)

end Integrality

section Dilation
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def dilation (V : Matrix m n ℂ) : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks 0 Vᴴ V (1 - V * Vᴴ)

omit [Fintype m] [DecidableEq n] in
theorem dilation_hermitian (V : Matrix m n ℂ) :
    (dilation V)ᴴ = dilation V := by
  simp [dilation,fromBlocks_conjTranspose]

theorem dilation_squared (V : Matrix m n ℂ) (iso : Vᴴ * V = 1) :
    dilation V * dilation V = 1 := by
  have h : V * (Vᴴ * V) * Vᴴ = V * Vᴴ := by rw [iso, Matrix.mul_one]
  have h' : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    simpa only [Matrix.mul_assoc] using h
  have L : Vᴴ * (1 - V * Vᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, iso, Matrix.one_mul, sub_self]
  have M : (1 - V * Vᴴ) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, iso, Matrix.mul_one, sub_self]
  have N : V * Vᴴ + (1 - V * Vᴴ) * (1 - V * Vᴴ) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,h',sub_self,sub_zero]
    exact add_sub_cancel _ _
  rw [dilation, fromBlocks_multiply]
  simp [iso,L,M,N,fromBlocks_one]

omit [DecidableEq n] in
theorem dilation_action (V : Matrix m n ℂ) (x : n → ℂ) :
    dilation V *ᵥ (Sum.elim x (0 : m → ℂ)) = Sum.elim (0 : n → ℂ) (V *ᵥ x) := by
  rw [dilation,fromBlocks_mulVec]
  change Sum.elim ((0 : Matrix n n ℂ) *ᵥ x + Vᴴ *ᵥ 0)
    (V *ᵥ x + (1 - V * Vᴴ) *ᵥ 0) = _
  simp
end Dilation


section Completion
variable {n m r : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]

/-- Algebra of the correction, without diagonalizing a matrix.
    D is A - I, T = -H + D L, and the correcting factor is I + T D. -/
theorem factor (D H L : Matrix n n ℂ) (hd : Dᴴ = D)
    (hc : H * D = D * H) (ht : H + Hᴴ = 1) :
    let T := -H + D * L
    let G := -(L + Lᴴ + T + Tᴴ + Tᴴ * (1+D) * T)
    (1 + T * D)ᴴ * (1 + D) * (1 + T * D) + D * G * D = 1 := by
  dsimp only
  have rel : D - H * D - D * Hᴴ = 0 := by
    rw [hc,sub_sub, ← Matrix.mul_add, ht, Matrix.mul_one, sub_self]
  simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_one,hd]
  calc
    _ = 1 + (D - H * D - D * Hᴴ) := by
      simp only [conjTranspose_neg]
      noncomm_ring
    _ = 1 := by rw [rel,add_zero]

/-- Q stacks the summands of a Gram decomposition of G. -/
def corrected (B : Matrix m n ℂ) (H L : Matrix n n ℂ) (Q : Matrix r n ℂ) :=
  let D := Bᴴ * B - 1
  let T := -H + D * L
  fromRows (B * (1 + T * D)) (Q * D)

theorem corrected_isometry (B : Matrix m n ℂ) (H L : Matrix n n ℂ)
    (Q : Matrix r n ℂ) (ht : H + Hᴴ = 1)
    (hc : H * (Bᴴ * B - 1) = (Bᴴ * B - 1) * H)
    (gram : let D := Bᴴ * B - 1
            let T := -H + D * L
            Qᴴ * Q = -(L + Lᴴ + T + Tᴴ + Tᴴ * (1+D) * T)) :
    (corrected B H L Q)ᴴ * corrected B H L Q = 1 := by
  let D := Bᴴ * B - 1
  have hd : Dᴴ = D := by simp [D]
  have he : (1 : Matrix n n ℂ) + D = Bᴴ * B := by
    dsimp [D]
    abel
  have E := factor D H L hd hc ht
  dsimp only at gram E
  rw [← gram] at E
  rw [he] at E
  unfold corrected
  dsimp only
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_mul,conjTranspose_mul, hd]
  simpa only [Matrix.mul_assoc,D] using E

omit [Fintype r] in
theorem correct_on_fixed_space (B : Matrix m n ℂ) (H L : Matrix n n ℂ)
    (Q : Matrix r n ℂ) (x : n → ℂ) (hx : (Bᴴ * B) *ᵥ x = x) :
    corrected B H L Q *ᵥ x = Sum.elim (B *ᵥ x) (0 : r → ℂ) := by
  have hz : (Bᴴ * B - 1) *ᵥ x = 0 := by rw [sub_mulVec,hx,one_mulVec,sub_self]
  simp only [corrected,fromRows_mulVec,← mulVec_mulVec,add_mulVec,one_mulVec,hz,mulVec_zero,add_zero]

end Completion
end
end Deterministic
