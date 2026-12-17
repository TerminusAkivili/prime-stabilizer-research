import GramTiles
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

omit [Fintype N] [DecidableEq N] [Fact p.Prime] in
theorem mem_abs (h : x∈D p) : |x|∈D p := by
  rcases le_total 0 x with k|k
  · rwa [abs_of_nonneg k]
  rw [abs_of_nonpos k];exact (D p).neg_mem h

theorem block_sum (H : Matrix N N ℝ) (a b : N) :
    (∑ i,∑ j,tile i j (H i j)) a b=
      (if a=b then ∑ j,(|H a j|+|H j a|) else 0) + H a b+H b a := by
  simp only [tile,Matrix.sum_apply,Matrix.add_apply,Finset.sum_add_distrib]
  have first (h : N → N → ℝ) : ∑ i,∑ j,block i i (h i j) a b=
      if a=b then ∑ j,h a j else 0 := by
    rw [sum_comm];simp [block]
  have second (h : N → N → ℝ) : ∑ i,∑ j,block j j (h i j) a b=
      if a=b then ∑ j,h j a else 0 := by
    rw [sum_comm];exact first (fun x y => h y x)
  rw [first (fun i j => |H i j|),second (fun i j => |H i j|)]
  have mixed (h : N → N → ℝ) : ∑ i,∑ j,block i j (h i j) a b=h a b := by
    rw [sum_comm];simp [block]
  have other : ∑ i,∑ j,block j i (H i j) a b=H b a := by
    rw [sum_comm];exact mixed (fun x y => H y x)
  rw [mixed H,other];split <;> simp

def upper (G : Matrix N N ℝ) := Matrix.of fun i j =>
  if (Fintype.equivFin N) i < (Fintype.equivFin N) j then G i j else 0

omit [DecidableEq N] in
theorem upper_pair (a : G.IsHermitian) (i j : N) (n : i≠j) :
    upper G i j+upper G j i=G i j ∧
    |upper G i j|+|upper G j i|=|G i j| := by
  have e : G j i=G i j := by simpa using congrArg (fun x => x i j) a.eq
  have t : Fintype.equivFin N i ≠ Fintype.equivFin N j :=
    (Fintype.equivFin N).injective.ne n
  rcases t.lt_or_gt with l|l <;> simp [upper,l,not_lt.mpr l.le,e]

theorem diagonal_sum (a : G.IsHermitian) (i : N) :
    ∑ j,(|upper G i j|+|upper G j i|)=∑ j∈univ.erase i,|G i j| := by
  rw [← add_sum_erase _ _ (mem_univ i)]
  have z : upper G i i=0 := by simp [upper]
  rw [z,abs_zero,zero_add,zero_add]
  exact sum_congr rfl fun j v => (upper_pair a i j (mem_erase.mp v).1.symm).2

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.block_sum
#print axioms Synthesis.Gram.diagonal_sum
