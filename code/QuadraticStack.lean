import QuadraticOptimal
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

open Weyl (bracket_scale bracket_scale_left)

variable [DecidableEq X] {A : Matrix X X ℂ}

theorem Model.inner (h : Model d A) (x y : X → ℂ) :
    bracket (linear A x) (linear A y)=(d:ℂ)*bracket x y := by
  rw [← pairing,← linear_adj,h.herm,linear_apply,linear_apply,mulVec_mulVec,h.square,
    smul_mulVec,one_mulVec,bracket_scale]

abbrev Flag (d l : ℕ) := Option (Fin (2^l-(d+1)))

def blocks (d l : ℕ) (A : Matrix X X ℂ) (j : Flag d l × Bit) : Op X X :=
  if j.2=0 then amp l • LinearMap.id else
  if j.1=none then amp l • linear A else 0

omit [DecidableEq X] in
theorem common (l : ℕ) (x y : X → ℂ) :
    bracket (amp l • x) (amp l • y)=((2:ℂ)^l)⁻¹*bracket x y := by
  rw [bracket_scale_left,bracket_scale,← mul_assoc,amp_product]

omit [DecidableEq X] in
theorem stacked_mem (d l : ℕ) (h : InRing 2 A) (j : Flag d l × Bit) :
    InRing 2 (array (blocks d l A j)) := by
  intro x y
  simp only [array,Matrix.of_apply,blocks]
  split_ifs
  · exact (ringP 2).mul_mem (amp_ring l) (show point y x∈ringP 2 from by
      unfold point;split <;> simp)
  · simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,linear_point]
    exact (ringP 2).mul_mem (amp_ring l) (h _ _)
  exact (ringP 2).zero_mem

theorem stack_balanced (h : Model d A) (t : d+1≤2^l) :
    Balanced (V:=fun _ => X) (blocks d l A) := by
  intro x y
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have v : (∑ b,bracket (blocks d l A (none,b) x) (blocks d l A (none,b) y))=
      ((2:ℂ)^l)⁻¹*((1+d)*bracket x y) := by
    simp only [sum_two,blocks,if_true,one_ne_zero,if_false,LinearMap.smul_apply,
      LinearMap.id_apply,common,h.inner]
    ring
  have u (j : Fin (2^l-(d+1))) :
      (∑ b,bracket (blocks d l A (some j,b) x) (blocks d l A (some j,b) y))=
      ((2:ℂ)^l)⁻¹*bracket x y := by
    simp only [sum_two,blocks,if_true,one_ne_zero,if_false,Option.some_ne_none,
      LinearMap.smul_apply,LinearMap.id_apply,common,LinearMap.zero_apply]
    simp [bracket]
  simp only [v,u,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub t,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring

end Qubit

end
end Synthesis
#print axioms Synthesis.Qubit.Model.inner
#print axioms Synthesis.Qubit.stacked_mem
#print axioms Synthesis.Qubit.stack_balanced
