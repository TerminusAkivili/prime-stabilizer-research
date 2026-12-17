import SpecGram
import GramSymmetric
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace RealLift
variable {I J : Type} [Fintype I] [Fintype J] {v : I → L} {M : Matrix I I ℝ}

def gram (k : Kron L) (v : I → L) := Matrix.of fun i j => (k.tr (v i) (v j):ℝ)

omit [Fintype I] in
theorem gram_entry (k : Kron L) (v : I → L) [FiniteDimensional ℚ L] (i j : I) :
    (gram k v i j:ℂ)=∑ σ : L →ₐ[ℚ] ℂ,conj (σ (v i))*σ (v j) := by
  rw [gram,Matrix.of_apply,Complex.ofReal_ratCast,k.tr_sum]

omit [Fintype I] in
theorem gram_symm (k : Kron L) (v : I → L) : (gram k v).IsHermitian :=
  IsHermitian.ext fun i j => by
    rw [star_trivial,gram,Matrix.of_apply,Matrix.of_apply,k.tr_symm]

theorem formula (k : Kron L) (v : I → L) [FiniteDimensional ℚ L] (x : I → ℝ) :
    star x ⬝ᵥ gram k v *ᵥ x=∑ σ : L →ₐ[ℚ] ℂ,‖∑ i,(x i:ℂ)*σ (v i)‖^2 := by
  apply Complex.ofReal_injective
  rw [star_trivial]
  simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,gram_entry,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum,map_mul,Complex.conj_ofReal]
  conv_rhs => arg 2;ext σ;rw [sum_mul_sum]
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_pos (k : Kron L) (h : LinearIndependent ℚ v) : (gram k v).PosDef := by
  letI := k.finite
  apply PosDef.of_dotProduct_mulVec_pos (gram_symm k v)
  intro x n;rw [formula]
  refine sum_pos' (fun _ _ => sq_nonneg _) ?_
  by_contra! e
  have z (σ : L →ₐ[ℚ] ℂ) : ∑ i,(x i:ℂ)*σ (v i)=0 := by
    by_contra m
    exact (e σ (mem_univ _)).not_gt (pow_pos (norm_pos_iff.mpr m) 2)
  let f : L →ₗ[ℚ] (Unit → L) := LinearMap.pi fun _ => LinearMap.id
  have d := h.map' f (LinearMap.ker_eq_bot.mpr fun _ _ q => congrFun q ())
  have q := Spectral.separated k d (fun i => (x i:ℂ)) (fun _ => z)
  exact n (funext fun i => Complex.ofReal_eq_zero.mp (congrFun q i))

omit [Fact p.Prime] in
theorem cleared (p : ℕ) (u : I → ℚ) :
    ∃ r : ℝ,0<r ∧ ∀ i,r*u i∈D p := by
  let d (i : I) := (u i).den
  have n : 0<∏ i,d i := prod_pos (fun i _ => Nat.pos_of_ne_zero (u i).den_ne_zero)
  refine ⟨↑(∏ i,d i),by exact_mod_cast n,fun i => ?_⟩
  obtain ⟨a,e⟩ := dvd_prod_of_mem d (mem_univ i)
  have v : (d i:ℝ)*(u i:ℝ)=(u i).num := by
    simpa only [d,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using congrArg (fun q : ℚ => (q:ℝ)) (u i).den_mul_eq_num
  rw [e,Nat.cast_mul,mul_comm (d i:ℝ),mul_assoc,v]
  exact (D p).mul_mem (by simp) (by simp)

end RealLift

end
end Synthesis
#print axioms Synthesis.RealLift.gram_pos
#print axioms Synthesis.RealLift.cleared
