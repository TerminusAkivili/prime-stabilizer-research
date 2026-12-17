import FidelityLimit
import ExactRoutes

/- The buffer starts from the actual cubic phase dictionary. No
postselection hypothesis is added to the planar argument. -/
open Finset RankTransfer RegisterPath ComplexConjugate
open scoped Classical
namespace Fidelity
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype X] [Fintype Y] [Fintype Z]
    {f : X → ℂ} {g : Y → ℂ} {a b δ : ℝ}

open CubicBound Postselect Real
variable {n : ℕ} {L : Type} [Fintype L]

def triples (p n : ℕ) : Samples p n ≃ (Fin n → Triple p) where
  toFun v i := (v (i,0),v (i,1),v (i,2))
  invFun t z := ![(t z.1).1,(t z.1).2.1,(t z.1).2.2] z.2
  left_inv v := by funext ⟨i,j⟩; fin_cases j <;> rfl
  right_inv t := rfl

theorem triples_aff : Gauss.Aff (triples p n) := by intro x y; funext i; simp [triples]

theorem triples_value (x : Samples p n) :
    copies n cubic (triples p n x) = Planar.cubics p n x := by
  change (∏ i, χ (x (i,0)*x (i,1)*x (i,2))) = χ (∑ i, x (i,0)*x (i,1)*x (i,2))
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

theorem decomp_rays (odd : (2:F) ≠ 0) {y : Samples p n → ℂ}
    (h : Decomposes (dict p _) L y) : Decomposes (rays p n) L y := by
  obtain ⟨s,k,rfl⟩ := h
  exact ⟨s,fun i => or_iff_not_imp_left.mpr (Gauss.Form.to_stabilizer (k i) odd),rfl⟩

theorem exact_anchor (odd : (2:F) ≠ 0) (h : Planar.ExactCubic p n δ)
    (e : Decomposes (dict p _) L (copies n (cubic (p:=p)))) :
    exp (n*δ) ≤ Fintype.card L := by
  obtain ⟨s,k,r⟩ := e
  apply h L
  apply decomp_rays odd
  refine ⟨fun i x => s i (triples p n x),fun i => Gauss.Form.pull (k i) triples_aff,?_⟩
  funext x
  rw [sum_apply,← triples_value,← r,sum_apply]

theorem anchor (odd : (2:F) ≠ 0) (h : ∀ n : ℕ, 0 < n → Planar.CubicEstimate p n δ) :
    Anchor p δ := by
  intro n
  by_cases hn : n=0
  · subst n
    simpa only [mass_copies,pow_zero] using Bound.trivial p (copies 0 (cubic (p:=p)))
  have e : Bound p (Planar.cubics p n)
      (mass (Planar.cubics p n)*(exp (n*δ))⁻¹) :=
    fun L _ y hy => h n (Nat.pos_of_ne_zero hn) L y (decomp_rays odd hy)
  rw [← mass_move (triples p n) triples_value,mass_copies,
    ← Real.exp_neg,← mul_neg,Real.exp_nat_mul,← mul_pow] at e
  exact e.move (triples p n) triples_aff triples_value

variable [Module (ZMod p) X]

theorem of_rays {y : X → ℂ}
    (h : Decomposes {v | v=0 ∨ PauliLine.Ray p v} L y) (odd : (2:F)≠0) :
    Decomposes (dict p _) L y := by
  obtain ⟨s,k,rfl⟩ := h
  refine ⟨s,fun i => ?_,rfl⟩
  rcases k i with e|e
  · rw [e]; exact Gauss.Form.const p 0
  exact Gauss.Form.of_stabilizer (PauliLine.of_ray odd e)

theorem Stable.overlap (hf : Stable p δ f a) (ha : Anchor p δ) (odd : (2:F)≠0)
    {v : X → ℂ} (h : Decomposes {z | z=0 ∨ PauliLine.Ray p z} L v) :
    ‖bracket f v‖^2 ≤ Fintype.card L * a * mass v :=
  hf.bound ha L _ (of_rays h odd)

theorem Stable.error (hf : Stable p δ f a) (ha : Anchor p δ) (odd : (2:F)≠0)
    (unit : mass f=1) {v : X → ℂ} (h : Decomposes {z | z=0 ∨ PauliLine.Ray p z} L v)
    {ε : ℝ} (small : distanceSq f v ≤ ε^2) (good : ε^2 < 1) :
    1-ε^2 ≤ Fintype.card L * a := by
  have hp : 0 < mass v := by
    apply (mass_nonneg v).lt_of_ne
    intro e
    rw [(mass_zero _).mp e.symm,distanceSq,sub_zero,unit] at small
    exact not_lt.mpr small good
  exact (sub_le_sub_left small _).trans
    (distance_bound _ _ unit hp _ (hf.overlap ha odd h))

end
end Fidelity
#print axioms Fidelity.anchor
#print axioms Fidelity.Stable.error
