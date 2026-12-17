import RealOrder
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace RealLift
variable {I J : Type} [Fintype I] [Fintype J] {v : I → L} {M : Matrix I I ℝ}

variable {x : L}

theorem Represents.adjoint (u : Represents x v M) (k : Kron L) (e : conj x.val=x.val) :
    Mᵀ*gram k v=gram k v*M := by
  letI := k.finite
  ext i j
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,gram_entry,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  have t : σ x=conj (σ x) :=
    good_apply (k.compatible x.property) σ.toRingHom (x:=x) (y:=x) rfl e.symm
  calc
    _ = conj (σ x*σ (v i))*σ (v j) := by
      rw [← u σ i,map_sum,sum_mul]
      exact sum_congr rfl fun l _ => by rw [map_mul,Complex.conj_ofReal,mul_assoc]
    _ = conj (σ (v i))*(σ x*σ (v j)) := by rw [map_mul,← t];ring
    _ = _ := by
      rw [← u σ j,mul_sum]
      exact sum_congr rfl fun l _ => by ring

theorem Represents.lift (u : Represents x v M) (k : Kron L) (e : conj x.val=x.val)
    (li : LinearIndependent ℚ v) (m : Gram.Internal p M) :
    ∃ (J : Type) (_ : Fintype J) (E : Matrix J I ℝ) (F : Matrix I J ℝ) (T : Matrix J J ℝ),
      Gram.Internal p T ∧ Tᵀ=T ∧ F*E=1 ∧ T*E=E*M := by
  obtain ⟨r,h,w⟩ := cleared p (fun i : I×I => k.tr (v i.1) (v i.2))
  have g : Gram.Internal p (r • gram k v) := fun i j => w (i,j)
  exact Gram.symmetric_lift g ((gram_pos k li).smul h) m
    (by rw [Matrix.mul_smul,Matrix.smul_mul,u.adjoint k e])

end RealLift

end
end Synthesis
#print axioms Synthesis.RealLift.Represents.adjoint
#print axioms Synthesis.RealLift.Represents.lift
