import GramSum
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Gram
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {G H : Matrix N N ℝ} {x y : ℝ}

theorem dominant (m : ∀ i j,G i j∈D p) (a : G.IsHermitian) (h : Strict G) : Factors p G := by
  let w i := G i i-∑ j∈univ.erase i,|G i j|
  have wm (i) : w i∈D p := (D p).sub_mem (m i i) ((D p).sum_mem
    (fun j _ => mem_abs (m i j)))
  have b (i j) : upper G i j∈D p := by
    simp only [upper,Matrix.of_apply];split;exact m _ _;exact (D p).zero_mem
  have p₁ := Factors.sum (fun i => diagonal i (wm i) (sub_nonneg.mpr (h i).le))
  have p₂ := Factors.sum (fun i => Factors.sum (fun j => two_sites i j (b i j)))
  convert p₁.add p₂ using 1
  ext i j
  rw [Matrix.add_apply,block_sum,Matrix.sum_apply,diagonal_sum a]
  have d : (∑ x,block x x (w x) i j)=if i=j then w i else 0 := by simp [block]
  rw [d]
  by_cases e : i=j
  · subst j
    have v : upper G i i=0 := by simp [upper]
    rw [if_pos rfl,if_pos rfl,v];unfold w;ring
  rw [if_neg e,if_neg e,zero_add,zero_add];exact (upper_pair a i j e).1.symm

/-- Localized positive Gram decomposition in every finite dimension.
The equality is exact, although density is used to choose the first block. -/
theorem localized (m : ∀ i j,G i j∈D p) (h : G.PosDef) : Factors p G := by
  obtain ⟨B,b,d⟩ := approximate p h
  have u (i j) : residual G B i j∈D p :=
    (D p).sub_mem (m i j) ((D p).sum_mem (fun k _ => (D p).mul_mem (b k i) (b k j)))
  have a : (residual G B).IsHermitian := by
    apply Matrix.ext;intro i j
    have v : G j i=G i j := by simpa using congrArg (fun x => x i j) h.isHermitian.eq
    rw [conjTranspose_apply,star_trivial]
    simp only [residual,Matrix.of_apply,v]
    exact congrArg _ (sum_congr rfl (fun _ _ => mul_comm _ _))
  let V := Matrix.of (fun i j => ∑ l,B l i*B l j)
  have k : Factors p V := ⟨N,inferInstance,B,b,fun _ _ => rfl⟩
  have e : G=V+residual G B := by ext i j;simp [V,residual]
  rw [e]
  exact k.add (dominant u a d)

end Gram

end
end Synthesis
#print axioms Synthesis.Gram.dominant
#print axioms Synthesis.Gram.localized
