import GramSplit
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

variable {A : Matrix N N ℝ}

omit [DecidableEq N] [Fintype N] [Fintype I] [Fact p.Prime] in
theorem Internal.transpose {V : Matrix I N ℝ} (v : Internal p V) :
    Internal p Vᵀ := fun i j => v j i

omit [DecidableEq N] [Fintype I] [Fact p.Prime] in
theorem Internal.mul {J : Type} {V : Matrix I N ℝ} {W : Matrix N J ℝ}
    (v : Internal p V) (w : Internal p W) : Internal p (V*W) :=
  fun i j => (D p).sum_mem (fun k _ => (D p).mul_mem (v i k) (w k j))

omit [DecidableEq N] [Fintype N] [Fact p.Prime] in
theorem Internal.add (a : Internal p G) (b : Internal p H) : Internal p (G+H) :=
  fun i j => (D p).add_mem (a i j) (b i j)

omit [DecidableEq N] [Fintype N] [Fact p.Prime] in
theorem Internal.sub (a : Internal p G) (b : Internal p H) : Internal p (G-H) :=
  fun i j => (D p).sub_mem (a i j) (b i j)

/-- Every self-adjoint action for a positive definite Gram matrix
over the localization extends to a symmetric matrix for the standard
form, on a larger space over the same ring. -/
theorem symmetric_lift (g : Internal p G) (h : G.PosDef) (a : Internal p A) (d : Aᵀ*G=G*A) :
    ∃ (J : Type) (_ : Fintype J) (E : Matrix J N ℝ) (F : Matrix N J ℝ) (T : Matrix J J ℝ),
      Internal p T ∧ Tᵀ=T ∧ F*E=1 ∧ T*E=E*A := by
  obtain ⟨J,j,E,F,m,k,b,u⟩ := split_factor g h
  let Y := E*A
  have r : Yᵀ*E=Eᵀ*Y := by
    unfold Y
    rw [transpose_mul,Matrix.mul_assoc,b,d,← Matrix.mul_assoc,b]
  have sym : (Yᵀ*E)ᵀ=Yᵀ*E := by rw [transpose_mul,transpose_transpose,r]
  have q := m.mul a
  let T := Y*F+(Y*F)ᵀ-Fᵀ*(Yᵀ*E)*F
  refine ⟨J,j,E,F,T,((q.mul k).add (q.mul k).transpose).sub
    ((k.transpose.mul (q.transpose.mul m)).mul k),?_,u,?_⟩
  · unfold T
    rw [transpose_sub,transpose_add,transpose_transpose,transpose_mul (Fᵀ*(Yᵀ*E)) F,
      transpose_mul Fᵀ (Yᵀ*E),transpose_transpose,sym,← Matrix.mul_assoc Fᵀ _ F,add_comm]
  change T*E=Y
  unfold T
  rw [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc Y F,u,Matrix.mul_one,
    Matrix.mul_assoc _ F E,u,Matrix.mul_one,transpose_mul,Matrix.mul_assoc Fᵀ Yᵀ E,add_sub_cancel_right]

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.symmetric_lift
