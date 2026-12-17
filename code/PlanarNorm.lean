import PlanarRecords
open Finset ComplexConjugate RankTransfer
open scoped BigOperators
namespace Planar
noncomputable section

abbrev Kernel (X : Type) := X → X → ℂ

variable {X Z : Type} [Fintype X] [Fintype Z]

def applyK (U : Kernel X) (v : X → ℂ) (x : X) := ∑ z, U x z * v z
def cross (U V : Kernel X) (x y : X) := ∑ z, U x z * conj (V y z)
def frob (U : Kernel X) := ∑ x, ∑ y, ‖U x y‖^2
def Contract (U : Z → Kernel X) (r : ℝ) : Prop :=
  ∀ v : X → ℂ, (𝔼 a, mass (applyK (U a) v)) ≤ r * mass v

theorem Contract.frobenius {U : Z → Kernel X} {r : ℝ} (h : Contract U r) :
    (𝔼 a, frob (U a)) ≤ Fintype.card X*r := by
  classical
  have line (y : X) (_ : y ∈ univ) : (𝔼 a, ∑ x, ‖U a x y‖^2) ≤ r := by
    have e : mass (Amplification.delta y) = 1 := by
      unfold mass
      rw [sum_eq_single y]
      · simp [Amplification.delta]
      · intro x _ hx; simp [Amplification.delta,hx]
      · simp
    have v := h (Amplification.delta y)
    rw [e,mul_one] at v
    simpa [mass,applyK,Amplification.delta] using v
  unfold frob
  simp only [expect_sum_comm]
  rw [sum_comm]
  simpa only [expect_sum_comm,sum_const,nsmul_eq_mul,card_univ] using sum_le_sum line

theorem Contract.gram {U V : Z → Kernel X} {r s : ℝ}
    (h : Contract U r) (k : Contract V s) (hr : 0 ≤ r) :
    (𝔼 a : Pair Z, frob (cross (U a.1) (V a.2))) ≤ Fintype.card X*(r*s) := by
  have col (b : Z) (y : X) (_ : y ∈ univ) :
      (𝔼 a, ∑ x, ‖cross (U a) (V b) x y‖^2) ≤ r*(∑ z, ‖V b y z‖^2) := by
    simpa [mass,applyK,cross] using h (fun z => conj (V b y z))
  have e (b : Z) (_ : b ∈ univ) :
      (𝔼 a, frob (cross (U a) (V b))) ≤ r*frob (V b) := by
    unfold frob
    simp only [expect_sum_comm]
    rw [sum_comm]
    simpa only [expect_sum_comm,← mul_sum] using sum_le_sum (col b)
  rw [avg_pair,expect_comm]
  refine (expect_le_expect e).trans ?_
  rw [← mul_expect,mul_left_comm]
  exact mul_le_mul_of_nonneg_left k.frobenius hr

open scoped Classical in
def permK (u : Equiv.Perm X) (x z : X) : ℂ := if x = u z then 1 else 0

theorem perm_join (u v : Equiv.Perm X) (x y : X) :
    cross (permK u) (permK v) x y = permK (v.symm.trans u) x y := by
  classical
  rw [cross,sum_eq_single (v.symm y)]
  · simp [permK]
  · intro z _ hz
    have ne : y ≠ v z := fun e => hz ((v.eq_symm_apply.mpr e.symm))
    simp [permK,ne]
  · simp

theorem scaled_join {U V : Kernel X} {u v : Equiv.Perm X} {c d : ℂ}
    (hu : ∀ x z, U x z = c*permK u x z) (hv : ∀ x z, V x z = d*permK v x z)
    (x y : X) :
    cross U V x y = c*conj d*permK (v.symm.trans u) x y := by
  rw [← perm_join,cross,cross,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [hu,hv,map_mul]
  ring

omit [Fintype Z] in
theorem monomial (U : Kernel X) (u : Equiv.Perm X) (a : X → ℂ)
    (ha : ∀ z, ‖a z‖ = 1) (hu : ∀ x z, U x z = a z * permK u x z) (v : X → ℂ) :
    mass (applyK U v) = mass v := by
  classical
  unfold mass
  symm
  refine Fintype.sum_equiv u _ _ ?_
  intro z
  rw [applyK,sum_eq_single z]
  · simp [hu,ha,permK]
  · intro x _ hx
    simp [hu,permK,hx.symm]
  · simp

end
end Planar
#print axioms Planar.Contract.gram

