import GeoOrdinary
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y I : Type} {P : Board X} {Q : Board Y}

theorem Board.Local.flip {f : X → Y → ℂ} (h : P.Local Q f) :
    Q.Local P (fun y x => f x y) := by
  induction h with
  | atPoint z h => exact .atPoint z fun _ _ _ _ hy hx => h _ _ _ _ hx hy
  | mul _ _ h k => exact h.mul k

namespace Ordinary
variable (S : Ordinary) [Fintype X]

theorem unbundle [Fintype I] (P : Board X) (f : I → X → ℂ) :
    S.val P (∑ i, f i) ≤ S.val (bundled P I) (blocks P f) := by
  have pr : P.Follows (bundled P I) Prod.fst := fun _ _ _ h => h.1
  refine le_trans (le_of_eq ?_) (S.restrict _ _ _ _ pr.select.flip)
  congr 1
  funext x
  simp only [sum_apply,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul]
  rw [sum_eq_single x]
  · simp only [if_true,blocks]
    rw [sum_comm]
    simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem sum (P : Board X) (s : Finset I) (f : I → X → ℂ) {w : ℝ}
    (e : width P.sites = w) (hw : 0 < w) :
    S.val P (∑ i ∈ s, f i) ^ (1/w) ≤ ∑ i ∈ s, S.val P (f i) ^ (1/w) := by
  subst w
  let l := fun i : ↥s => f i.val
  have h := rpow_le_rpow (S.nonneg _ _) (S.unbundle P l) (by positivity : 0 ≤ 1/width P.sites)
  rw [S.directSum P l hw] at h
  rw [← s.sum_coe_sort f,← s.sum_coe_sort (fun i => S.val P (f i) ^ (1/width P.sites))]
  exact h

theorem sub (P : Board X) (f g : X → ℂ) {w : ℝ}
    (e : width P.sites = w) (hw : 0 < w) :
    S.val P (f-g) ^ (1/w) ≤ S.val P f ^ (1/w) + S.val P g ^ (1/w) := by
  have l : P.Follows P id := fun _ _ _ h => h
  have h : S.val P (-g) ≤ S.val P g := by
    simpa only [id_eq,neg_one_mul,Pi.neg_def] using S.pull g _ _ l (.constant (-1))
  have k := S.sum P (univ : Finset (Fin 2)) ![f,-g] e hw
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    ← sub_eq_add_neg] at k
  exact k.trans (add_le_add le_rfl (rpow_le_rpow (S.nonneg _ _) h (by positivity)))
end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.sum
#print axioms Planar.Geometry.Ordinary.sub
