import GramLocalized
import Mathlib.Data.Real.StarOrdered
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

def Internal (p : ℕ) {I J : Type} (V : Matrix I J ℝ) := ∀ i j,V i j∈D p

omit [Fintype N] [Fact p.Prime] in
theorem scalar_inside (m : x∈D p) : Internal p (x • (1:Matrix N N ℝ)) := by
  intro i j;rw [smul_one_eq_diagonal,diagonal_apply];split
  · exact m
  exact (D p).zero_mem

theorem shrink (h : G.PosDef) (p : ℕ) [Fact p.Prime] :
    ∃ s∈D p,∃ t∈D p,t*s=1 ∧ (G-s^2 • (1:Matrix N N ℝ)).PosDef := by
  obtain ⟨r,B,n,e⟩ := factor h
  have g : 1<(p:ℝ) := by exact_mod_cast (locality p).gt
  have u : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ g
  have c : 0<(p:ℝ) := by linarith
  have d : (p:ℝ)⁻¹^2<1 := by nlinarith [inv_pos.mpr c]
  obtain ⟨m,w⟩ := exists_pow_lt_of_lt_one n d
  let s := (p:ℝ)⁻¹^m
  have sm : s^2<r := by rw [← pow_mul,mul_comm,pow_mul] at w;exact w
  refine ⟨s,(D p).pow_mem (locality p).inv m,(p:ℝ)^m,(D p).pow_mem (by simp) m,
    by rw [← mul_pow,mul_inv_cancel₀ c.ne',one_pow],?_⟩
  have l : G-s^2 • (1:Matrix N N ℝ)=(r-s^2) • (1:Matrix N N ℝ)+Bᴴ*B := by
    rw [e,sub_smul];abel
  rw [l]
  exact (PosDef.one.smul (sub_pos.mpr sm)).add_posSemidef (posSemidef_conjTranspose_mul_self _)

/-- Include a small invertible block before factoring the residual.
This produces a left inverse over D, even when the determinant of G
is a nonunit. -/
theorem split_factor (g : Internal p G) (h : G.PosDef) :
    ∃ (J : Type) (_ : Fintype J) (E : Matrix J N ℝ) (F : Matrix N J ℝ),
      Internal p E ∧ Internal p F ∧ Eᵀ*E=G ∧ F*E=1 := by
  obtain ⟨s,a,t,b,c,v⟩ := shrink h p
  have k : Internal p (G-s^2 • (1:Matrix N N ℝ)) :=
    fun i j => (D p).sub_mem (g i j) (scalar_inside ((D p).pow_mem a 2) i j)
  obtain ⟨I,i,B,m,u⟩ := localized k v
  let C := Matrix.of B
  have e : Cᵀ*C=G-s^2 • (1:Matrix N N ℝ) := Matrix.ext fun i j => (u i j).symm
  refine ⟨N⊕I,inferInstance,fromRows (s • (1:Matrix N N ℝ)) C,
    fromCols (t • (1:Matrix N N ℝ)) 0,?_,?_,?_,?_⟩
  · rintro (i|i) j
    · exact scalar_inside a _ _
    exact m i j
  · rintro i (j|j)
    · exact scalar_inside b _ _
    exact (D p).zero_mem
  · rw [transpose_fromRows,fromCols_mul_fromRows,e,transpose_smul,transpose_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,← pow_two,add_sub_cancel]
  rw [fromCols_mul_fromRows,Matrix.zero_mul,add_zero,Matrix.smul_mul,Matrix.one_mul,smul_smul,c,
    one_smul]

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.split_factor
