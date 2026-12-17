import QuadraticSize
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
namespace Qubit
open Weyl (Register)
open Complex
variable {d l : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
open Matrix

variable {A : Matrix X X ℂ}

omit [Fintype X] in
theorem scalar_entries [DecidableEq X] (h : z∈ringP 2) :
    InRing 2 (z • (1:Matrix X X ℂ)) :=
  fun i j => (ringP 2).mul_mem h (identity_ring i j)

def spin [DecidableEq X] (A : Matrix X X ℂ) (z : ℂ) :=
  fromBlocks A (z • 1) (conj z • 1) (-A)

omit [Fintype X] in
theorem spin_entries [DecidableEq X] (u : InRing 2 A) (v : z∈ringP 2) :
    InRing 2 (spin A z) :=
  u.block (scalar_entries v) (scalar_entries (ring_star v)) (fun i j => (ringP 2).neg_mem (u i j))

omit [Fintype X] in
theorem spin_herm [DecidableEq X] (h : Aᴴ=A) (z : ℂ) :
    (spin A z)ᴴ=spin A z := by
  simp [spin,fromBlocks_conjTranspose,conjTranspose_smul,h]

theorem spin_tr [DecidableEq X] (A : Matrix X X ℂ) (z : ℂ) : (spin A z).trace=0 := by
  simp [Matrix.trace,Fintype.sum_sum_type,spin]

theorem spin_sq [DecidableEq X] (h : A*A=w • (1:Matrix X X ℂ)) (z : ℂ) :
    spin A z*spin A z=(w+z*conj z) • 1 := by
  have r : (z • (1:Matrix X X ℂ))*(conj z • 1)=(z*conj z) • 1 := by
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul]
  have t : (conj z • (1:Matrix X X ℂ))*(z • 1)=(z*conj z) • 1 := by
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm]
  rw [spin,fromBlocks_multiply,r,t,h,neg_mul_neg,h,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_neg,add_neg_cancel,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_neg,add_neg_cancel]
  conv_rhs => rw [← fromBlocks_one,fromBlocks_smul,smul_zero,add_smul]
  rw [add_comm ((z*conj z) • (1:Matrix X X ℂ))]

def rect (x y : ℤ) := (x:ℂ)-y*I

theorem rect_ring (x y : ℤ) : rect x y∈ringP 2 :=
  (ringP 2).sub_mem (by simp) ((ringP 2).mul_mem (by simp) (root_R 2))

theorem rect_norm (x y : ℤ) : rect x y*conj (rect x y)=(x:ℂ)^2+(y:ℂ)^2 := by
  rw [rect,map_sub,map_mul,map_intCast,map_intCast,conj_I]
  linear_combination -(y:ℂ)^2 * I_sq

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.spin_entries
#print axioms Synthesis.Qubit.spin_herm
#print axioms Synthesis.Qubit.spin_tr
#print axioms Synthesis.Qubit.spin_sq
#print axioms Synthesis.Qubit.rect_norm
