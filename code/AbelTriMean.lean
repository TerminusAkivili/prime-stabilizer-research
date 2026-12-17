import AbelTriple
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Sector
namespace Tri
variable {p n b d : ℕ} {γ : ℝ} {s : X →+ Y} (h : Reading s n p b) (i : Y)

include h

omit [Fintype Y] in
theorem surj (j : Y) : Function.Surjective (A s i j) :=
  factor_onto (h.blocks (Fin 3)).onto _

omit [Fintype Y] in
theorem bases : ∃ z : Y → Fin 3 → X, ∀ j,S s (z j)=one i j := by
  choose z hz using fun j => (h.blocks (Fin 3)).onto (one i j)
  exact ⟨z,hz⟩

variable (z : Y → Fin 3 → X) (hz : ∀ j,S s (z j)=one i j)

omit h [Fintype Y] [Fintype X] in
theorem indices (j : Y) (hz : S s (z j)=one i j) :
    sumMap s (z j)=i+i+j := by rw [sumMap,AddMonoidHom.comp_apply,hz,total_one]

omit h [Fintype Y] in
theorem local_plane (j : Y) (hz : S s (z j)=one i j) (f : X → ℂ) {δ : ℝ}
    (q : 8*√(dist (pure (piece (A s i j) (z j) (copies 3 f))))≤δ) :
    planeTest (prob s f i^2 * prob s f j) (portion (A s i j) (z j) (copies 3 f))
      (prob s f (i+i-j)*prob s f j^2) δ := by
  obtain ⟨a,b,c,d⟩ := coeffs s i j f
  obtain ⟨e,t,k⟩ := generators i j
  have l := piece_plane (S s) (A s i j) (z j) (copies 3 f) (one i j) (two i j) (three i j)
    (same_factor (S s) (span i j) (z j) (by rw [hz,sub_self];exact AddSubgroup.zero_mem _))
    (same_factor (S s) (span i j) (z j) (by rw [hz];exact e))
    (same_factor (S s) (span i j) (z j) (by rw [hz];exact t))
    (same_factor (S s) (span i j) (z j) (by rw [hz];exact k)) b c q
  rw [a,show one i j+two i j-three i j=last i j from rfl,d] at l
  exact l

omit h in
theorem lower (j : Y) (hz : S s (z j)=one i j) (f : X → ℂ) :
    prob s f i ^ 2 * prob s f j ≤ portion (A s i j) (z j) (copies 3 f) := by
  rw [← (coeffs s i j f).1]
  exact piece_le (S s) (A s i j) (z j) (copies 3 f) (one i j) (same_factor (S s) (span i j) (z j) (by rw [hz,sub_self];exact AddSubgroup.zero_mem _))

include hz
omit h in
theorem total_portion (hf : mass f=1) :
    (∑ j,portion (A s i j) (z j) (copies 3 f)) ≤ 1 := by
  let v := copies 3 f
  let P := prob (sumMap s) v
  have t (j : Y) : portion (A s i j) (z j) v ≤ P (i+i+j) := by
    rw [← indices i z j (hz j)]
    exact split_portion (sumMap s) (A s i j) (z j) (refine_sum s i j) v
  exact (sum_le_sum (fun j _ => t j)).trans_eq
    ((Equiv.sum_comp (Equiv.addLeft (i+i)) P).trans
      ((prob_total (sumMap s) v).trans (by rw [show v=copies 3 f from rfl,mass_copies,hf,one_pow])))

theorem mean (hg : 0<γ) (hf : mass f=1) :
    (∑ j, portion (A s i j) (z j) (copies 3 f) *
      rate d γ (pure (piece (A s i j) (z j) (copies 3 f)))) ≤
      (3*fee γ^2)*rate d γ f := by
  let v := copies 3 f
  have u : mass v=1 := by rw [show v=copies 3 f from rfl,mass_copies,hf,one_pow]
  let D := Channel.mask (sumMap s)
  let P (j : Y) := D.prob v j * rate d γ (D.out v j)
  have t (j : Y) : portion (A s i j) (z j) v * rate d γ (pure (piece (A s i j) (z j) v))
      ≤ fee γ * P (i+i+j) := by
    have r := split_cost (d:=d) (sumMap s) (A s i j) (z j) (surj h i j) (refine_sum s i j) hg v
    rw [indices i z j (hz j)] at r
    exact r
  refine (sum_le_sum (fun j _ => t j)).trans ?_
  rw [← mul_sum,show (∑ j,P (i+i+j))=∑ j,P j from Equiv.sum_comp (Equiv.addLeft (i+i)) P]
  have a : rate d γ v ≤ 3 * rate d γ f := by
    simpa [v] using rate_copies d hg hf (by decide : 0<3)
  refine (mul_le_mul_of_nonneg_left (D.rate_mean d hg u) (fee_pos hg).le).trans ?_
  have k := mul_le_mul_of_nonneg_left a (sq_nonneg (fee γ))
  linarith

end Tri

end
end AbelPauli
#print axioms AbelPauli.Tri.local_plane
#print axioms AbelPauli.Tri.mean
