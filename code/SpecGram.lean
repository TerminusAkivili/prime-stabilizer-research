import SpecPlaces
import Mathlib.RingTheory.Localization.Module
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

variable {v : I → J → L}

def pairing (k : Kron L) (v : I → J → L) : Matrix I I ℚ :=
  Matrix.of fun i l => ∑ j,k.tr (v i j) (v l j)

omit [Fintype I] in
theorem pairing_formula (k : Kron L) (v : I → J → L) (i l : I) [FiniteDimensional ℚ L] :
    (pairing k v i l:ℂ)=∑ j,∑ σ : L →ₐ[ℚ] ℂ,conj (σ (v i j))*σ (v l j) := by
  simp only [pairing,Matrix.of_apply,Rat.cast_sum,k.tr_sum]

theorem pairing_vector (k : Kron L) (v : I → J → L) (x : I → ℚ) (i : I) :
    (pairing k v *ᵥ x) i=∑ j,k.tr (v i j) ((∑ l,x l • v l) j) := by
  simp only [mulVec,dotProduct,pairing,Matrix.of_apply,sum_mul,Finset.sum_apply,Pi.smul_apply,
    map_sum,map_smul,smul_eq_mul]
  rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem pairing_diag (k : Kron L) (v : I → J → L) (x : I → ℚ)
    (m : pairing k v *ᵥ x=0) : ∑ l,x l • v l=0 := by
  let y := ∑ l,x l • v l
  have g (i) : ∑ j,k.tr (v i j) (y j)=0 :=
    (pairing_vector k v x i).symm.trans (congrFun m i)
  have b : ∑ j,k.tr (y j) (y j)=0 := by
    have e (j : J) : k.tr (y j) (y j) = ∑ i,x i*k.tr (v i j) (y j) := by
      calc
        _ = k.tr (y j) ((∑ l,x l • v l) j) := rfl
        _ = ∑ i,x i*k.tr (y j) (v i j) := by
          rw [Finset.sum_apply,map_sum]
          exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,map_smul];rfl
        _ = _ := sum_congr rfl fun _ _ => congrArg _ (k.tr_symm _ _)
    simp_rw [e]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← mul_sum,g,mul_zero]
  funext j
  by_contra z
  have u (i : J) : 0≤k.tr (y i) (y i) := by
    by_cases g : y i=0
    · rw [g,map_zero]
    exact (k.tr_pos _ g).le
  exact (k.tr_pos _ (show y j≠0 from z)).not_ge
    ((single_le_sum (f:=fun j => k.tr (y j) (y j)) (fun i _ => u i) (mem_univ j)).trans b.le)

theorem pairing_det (k : Kron L) [DecidableEq I] (u : LinearIndependent ℚ v) :
    (pairing k v).det≠0 := by
  intro e
  obtain ⟨x,n,m⟩ := exists_mulVec_eq_zero_iff.mpr e
  exact n (funext (Fintype.linearIndependent_iff.mp u x (pairing_diag k v x m)))

theorem pairing_kernel (k : Kron L) [FiniteDimensional ℚ L] (x : I → ℂ)
    (h : ∀ j,∀ σ : L →ₐ[ℚ] ℂ,∑ l,x l*σ (v l j)=0) :
    ((algebraMap ℚ ℂ).mapMatrix (pairing k v)) *ᵥ x=0 := by
  funext i
  change ∑ l, (pairing k v i l:ℂ)*x l=0
  simp only [pairing_formula,Finset.sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  simp_rw [mul_assoc, mul_comm (σ (v _ j))]
  rw [← mul_sum,h,mul_zero]

theorem separated (k : Kron L) (u : LinearIndependent ℚ v) (x : I → ℂ)
    (h : ∀ j,∀ σ : L →ₐ[ℚ] ℂ,∑ l,x l*σ (v l j)=0) : x=0 := by
  letI := k.finite
  by_contra n
  have b := exists_mulVec_eq_zero_iff.mp ⟨x,n,pairing_kernel k x h⟩
  rw [← RingHom.map_det] at b
  exact pairing_det k u ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp b)

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.pairing_det
#print axioms Synthesis.Spectral.separated
