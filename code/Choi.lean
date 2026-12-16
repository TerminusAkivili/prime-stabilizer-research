/- Normalized Choi projectors and their environment isometries. -/
import Lift
open Finset Matrix ComplexConjugate
namespace Catalytic
noncomputable section
variable {n m r : Type} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]

def withEnvironment (U : Matrix m n ℂ) (z : r → ℂ) : Matrix (m × r) n ℂ :=
  Matrix.of (fun i j => U i.1 j * conj (z i.2))

def unit (x : m → ℂ) := ∑ i, x i * conj (x i) = 1

omit [Fintype n] [Fintype m] [DecidableEq n] in
theorem reduced_entry (U : Matrix m n ℂ) (z : r → ℂ) (hz : unit z)
    (i k : m) (j l : n) :
    ∑ a, withEnvironment U z (i,a) j * conj (withEnvironment U z (k,a) l)
      = U i j * conj (U k l) := by
  calc
    _ = (U i j * conj (U k l)) * ∑ a, z a * conj (z a) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      simp only [withEnvironment,Matrix.of_apply,map_mul,starRingEnd_self_apply]
      ring
    _ = _ := by rw [show ∑ i, z i * conj (z i) = 1 from hz,mul_one]

omit [Fintype n] in
theorem isometry_environment (U : Matrix m n ℂ) (iso : Uᴴ * U = 1)
    (z : r → ℂ) (hz : unit z) :
    (withEnvironment U z)ᴴ * withEnvironment U z = 1 := by
  ext i j
  have entry : (Uᴴ*U) i j = (1 : Matrix n n ℂ) i j := congrArg (fun a : Matrix n n ℂ => a i j) iso
  rw [← entry,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro k _
  simp only [conjTranspose_apply,Complex.star_def,mul_comm (conj _)]
  exact reduced_entry U z hz k k j i

def choi (U : Matrix m n ℂ) (s : ℂ) (a : m × n) := U a.1 a.2 / s

theorem choi_unit (U : Matrix m n ℂ) (iso : Uᴴ*U=1)
    (s : ℂ) (real : conj s=s) (nz : s ≠ 0) (scale : s^2=Fintype.card n) :
    unit (choi U s) := by
  have col (j : n) : ∑ i, U i j * conj (U i j) = 1 := by
    have e := congrArg (fun M : Matrix n n ℂ => M j j) iso
    simpa [Matrix.mul_apply,Complex.star_def,mul_comm] using e
  unfold unit choi
  rw [Fintype.sum_prod_type,sum_comm]
  have col' (j : n) : ∑ i, U i j * conj (U i j) / (s*s) = 1 / (s*s) := by
    simp only [div_eq_mul_inv,← sum_mul,col]
  simp only [map_div₀,real,div_mul_div_comm,col',sum_const,card_univ,nsmul_eq_mul,← scale]
  field_simp

omit [Fintype n] [Fintype m] [DecidableEq n] in
theorem choi_entries (U : Matrix m n ℂ) (s : ℂ) (nz : s ≠ 0) (i k : m) (j l : n) :
    withEnvironment U (choi U s) (i,(k,l)) j =
       s * Deterministic.density (choi U s) ((i,j),(k,l)) := by
  simp only [withEnvironment,Matrix.of_apply,Deterministic.density,choi]
  rw [← mul_assoc,mul_div_cancel₀ _ nz]

end
end Catalytic
#print axioms Catalytic.choi_unit
#print axioms Catalytic.isometry_environment

