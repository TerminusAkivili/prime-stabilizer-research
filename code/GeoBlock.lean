import GeoMinor
open Finset Real
open scoped Classical Matrix
namespace Planar.Geometry
noncomputable section
variable {L X Y : Type} [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y]
  (a : L →+ X) (b : L →+ Y)

variable [Fintype L] [Fintype X] [Fintype Y]

def rowsAt : Matrix X (Pieces a b) ℂ :=
  Matrix.of (fun x q => flat a b x (b (Quotient.out q)))

def colsAt : Matrix (Pieces a b) Y ℂ :=
  Matrix.of (fun q y => flat a b (a (Quotient.out q)) y)

omit [Fintype X] [Fintype Y] in
theorem split_flat : rowsAt a b * colsAt a b = flat a b := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [rowsAt,colsAt,Matrix.of_apply]
  by_cases hx : ∃ i, a i=x
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : ∃ j, b j=y
    · obtain ⟨j,rfl⟩ := hy
      simp [block_entry,get_block]
    · have h (v : X) : flat a b v y = 0 := by
        exact if_neg (fun ⟨j,_,hj⟩ => hy ⟨j,hj⟩)
      simp [h]
  · have h (v : Y) : flat a b x v = 0 := by
      exact if_neg (fun ⟨i,hi,_⟩ => hx ⟨i,hi⟩)
    simp [h]

theorem flattening_rank : (flat a b).rank = Fintype.card (Pieces a b) := by
  apply le_antisymm _ (flat_lower a b)
  rw [← split_flat]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end
end Planar.Geometry
#print axioms Planar.Geometry.flattening_rank
