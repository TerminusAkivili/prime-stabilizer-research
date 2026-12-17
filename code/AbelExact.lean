import AbelQuota
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

theorem exact_arithmetic (hd : 2≤d) (q : Divisor d) {B r : ℕ}
    (hB : B ≤ parts d*n) (hr : (2:ℝ)^((n:ℝ)/200) ≤ (r:ℝ) ^ unitsNeeded q.val) :
    (2:ℝ)^((B:ℝ)/(200*parts d*topCopies d)) ≤ (r:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (units_pos q.val).ne').mp
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine le_trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_) hr
  have e : (B:ℝ)*unitsNeeded q.val ≤ (parts d:ℝ)*n*topCopies d :=
    by exact_mod_cast Nat.mul_le_mul hB (top_le q)
  have := parts_pos hd
  have := top_pos hd
  field_simp
  linarith only [e]

/-- Composite Theorem 7.1, for arbitrary finite products of arbitrary
finite abelian blocks, entangled stabilizer summands allowed. -/
theorem exact_products (hd : 2≤d) (anchor : ExactInput d)
    {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]
    (h : ∀ i,∀ x:V i,d • x=0) (u : ∀ i,V i → ℂ) (hu : ∀ i,mass (u i)=1) :
    (2:ℝ)^((nonfree u:ℝ)/(200*parts d*topCopies d)) ≤ rank (joint u) := by
  obtain ⟨q,n,b,t⟩ := exact_count hd h u hu
  exact exact_arithmetic hd q b ((anchor q n).trans (by exact_mod_cast t))

end
end AbelPauli
#print axioms AbelPauli.exact_products
