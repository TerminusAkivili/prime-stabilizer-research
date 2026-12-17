import PlanarCut
import Mathlib.LinearAlgebra.Matrix.Rank
open Finset Real
open scoped Classical Matrix
namespace Planar.Geometry
noncomputable section
variable {L X Y : Type} [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y]
  (a : L →+ X) (b : L →+ Y)

abbrev Pieces := L ⧸ (a.ker ⊔ b.ker)
def blockOf (i : L) : Pieces a b := i

/-- The flattening of an abelian code is an all-ones rectangle on
each occupied block and zero between different blocks. -/
theorem occupied (i j : L) :
    (∃ w, a w = a i ∧ b w = b j) ↔ blockOf a b i = blockOf a b j := by
  rw [blockOf,blockOf,QuotientAddGroup.eq,AddSubgroup.mem_sup]
  simp only [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨w,hw,hw'⟩
    exact ⟨w-i,by simp [hw],j-w,by simp [hw'],by abel⟩
  · rintro ⟨u,hu,v,hv,h⟩
    refine ⟨i+u,by simp [hu],?_⟩
    have he : i+u=j-v := by rw [eq_sub_iff_add_eq,add_assoc,h]; abel
    rw [he,map_sub,hv,sub_zero]

def flat : Matrix X Y ℂ :=
  Matrix.of (fun x y => if ∃ i, a i=x ∧ b i=y then 1 else 0)

theorem block_entry (i j : L) :
    flat a b (a i) (b j) = if blockOf a b i = blockOf a b j then 1 else 0 := by
  simp only [flat,Matrix.of_apply,occupied]

theorem get_block (q : Pieces a b) : blockOf a b (Quotient.out q) = q :=
  QuotientAddGroup.out_eq' q

theorem minor :
    (flat a b).submatrix (fun q : Pieces a b => a (Quotient.out q))
      (fun q : Pieces a b => b (Quotient.out q)) = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply,block_entry,get_block,Matrix.one_apply]

variable [Fintype L] [Fintype X] [Fintype Y]

theorem sampled_le {M N T : Type} [Fintype M] [Fintype N] [Fintype T]
    (A : Matrix M N ℂ) (f : T → M) (g : T → N) :
    (A.submatrix f g).rank ≤ A.rank := by
  let B := A.submatrix f (Equiv.refl N)
  have h := Matrix.rank_submatrix_le g (Equiv.refl T) B.transpose
  rw [Matrix.rank_transpose] at h
  rw [← Matrix.rank_transpose]
  exact h.trans (Matrix.rank_submatrix_le _ _ _)

theorem flat_lower : Fintype.card (Pieces a b) ≤ (flat a b).rank := by
  rw [← Matrix.rank_one (R:=ℂ),← minor a b]
  exact sampled_le _ _ _

end
end Planar.Geometry
#print axioms Planar.Geometry.flat_lower
