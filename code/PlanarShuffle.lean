import PlanarTypes

/- Sampling positions without replacement. Rows are positions, columns
are label types. Column sums bounded by the number of positions suffice.
The loss depends polynomially on N for a fixed number of types. -/
open Real Finset
open scoped BigOperators
namespace Planar
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

abbrev fiber (T y : I → K) := {σ : Equiv.Perm I // T ∘ σ = y}

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
def sameFiber (T y : I → K) (e : fiber T y) : fiber T T ≃ fiber T y where
  toFun z := ⟨e.val.trans z.val,by
    funext i
    exact (congrFun z.property (e.val i)).trans (congrFun e.property i)⟩
  invFun z := ⟨e.val.symm.trans z.val,by
    funext i
    change T (z.val (e.val.symm i)) = T i
    rw [← Function.comp_apply (f:=T) (g:=z.val),z.property,← congrFun e.property (e.val.symm i)]
    simp⟩
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp

theorem weight_le (T y : I → K) :
    (Fintype.card (fiber T y):ℝ) * (Fintype.card I:ℝ)^Fintype.card I ≤
    prefactor (Fintype.card I) (Fintype.card K) *
      (Fintype.card (Equiv.Perm I):ℝ) * ∏ i, (multiplicity T (y i):ℝ) := by
  by_cases h : Nonempty (fiber T y)
  · obtain ⟨e⟩ := h
    rw [← Fintype.card_congr (sameFiber T y e)]
    have hy : (∏ i, (multiplicity T (y i):ℝ)) = ∏ i, (multiplicity T (T i):ℝ) :=
      Fintype.prod_equiv e.val _ _ (by intro i; rw [← congrFun e.property i]; rfl)
    rw [hy]
    exact mass_bound T
  · haveI := not_nonempty_iff.mp h
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
    unfold prefactor
    positivity

omit [DecidableEq I] in
theorem avg_rows [Nonempty I] (T : I → K) (f : I → K → ℝ)
    (hn : ∀ i k, 0 ≤ f i k) (ok : ∀ k, ∑ i, f i k ≤ (Fintype.card I:ℝ)) :
    (∏ i, ∑ k, (multiplicity T k:ℝ)*f i k) ≤
      (Fintype.card I:ℝ)^Fintype.card I := by
  let n : ℝ := Fintype.card I
  have np : 0 < n := by unfold n; positivity
  let y (i) := ∑ k, (multiplicity T k:ℝ)*f i k
  have e : ∑ i, y i ≤ n*n := by
    unfold y
    rw [sum_comm]
    simp only [← mul_sum]
    have h := sum_le_sum (s:=univ) (fun k _ =>
      mul_le_mul_of_nonneg_left (ok k) (Nat.cast_nonneg (α:=ℝ) (multiplicity T k)))
    rw [← sum_mul,frequency_sum] at h
    exact h
  have pn (i) (_ : i ∈ univ) : 0 ≤ y i := sum_nonneg fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (hn i k)
  have bn (i) (_ : i ∈ univ) : y i ≤ n*exp (y i/n-1) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y i/n-1)) np.le
    rwa [sub_add_cancel,mul_div_cancel₀ _ np.ne'] at h
  have b := prod_le_prod pn bn
  rw [prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,sum_sub_distrib,
    show ∑ i, y i/n = (∑ i, y i)/n by simp only [div_eq_mul_inv,Finset.sum_mul],sum_const,card_univ,nsmul_eq_mul,mul_one] at b
  exact b.trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_iff₀ np).mpr e))))

theorem shuffle [Nonempty I] (T : I → K) (f : I → K → ℝ)
    (hn : ∀ i k, 0 ≤ f i k) (ok : ∀ k, ∑ i, f i k ≤ (Fintype.card I:ℝ)) :
    (𝔼 σ : Equiv.Perm I, ∏ i, f i (T (σ i))) ≤
      prefactor (Fintype.card I) (Fintype.card K) := by
  let P := prefactor (Fintype.card I) (Fintype.card K)
  let V := (Fintype.card I:ℝ)^Fintype.card I
  let X := (Fintype.card (Equiv.Perm I):ℝ)
  have pos : 0 < V := by unfold V; positivity
  let v (y : I → K) := ∏ i, f i (y i)
  let t (σ : Equiv.Perm I) := T ∘ σ
  have eq (y) : (∑ σ : fiber T y, v (t σ.val)) = (Fintype.card (fiber T y):ℝ)*v y := by
    have e (σ : fiber T y) : t σ.val = y := σ.property
    simp [e]
  have step (y) (_ : y ∈ univ) :
      (∑ σ : fiber T y, v (t σ.val))*V ≤
      P*X * ∏ i, ((multiplicity T (y i):ℝ)*f i (y i)) := by
    rw [eq,prod_mul_distrib,mul_right_comm,← mul_assoc]
    have hy : 0 ≤ v y := prod_nonneg (fun _ _ => hn _ _)
    exact mul_le_mul_of_nonneg_right (weight_le T y) hy
  have b := sum_le_sum step
  rw [← sum_mul,← mul_sum,Fintype.sum_fiberwise t (fun σ => v (t σ)),
      ← Fintype.prod_sum (κ:=fun _ : I => K) (fun i k => (multiplicity T k:ℝ)*f i k)] at b
  have p : 0 ≤ P*X := by unfold P X prefactor; positivity
  rw [avg_le_iff,mul_comm]
  exact (mul_le_mul_iff_left₀ pos).mp
    (b.trans (mul_le_mul_of_nonneg_left (avg_rows T f hn ok) p))

end
end Planar
#print axioms Planar.shuffle

