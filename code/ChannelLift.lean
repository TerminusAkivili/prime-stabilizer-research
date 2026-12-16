import Choi
open Finset Matrix ComplexConjugate Deterministic SplitSquares
namespace Catalytic
noncomputable section
variable {k n m r : Type} [Fintype k] [Fintype n] [Fintype m] [Fintype r]
variable (R : Subring ℂ)
def inside (M : Matrix m n ℂ) := ∀ i j, M i j ∈ R

omit [Fintype m] [Fintype r] in
theorem mul_inside {A : Matrix m n ℂ} {B : Matrix n r ℂ}
    (a : inside R A) (b : inside R B) : inside R (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact R.sum_mem (fun x _ => R.mul_mem (a i x) (b x j))

variable [DecidableEq n] [DecidableEq k]

omit [Fintype r] in
theorem correction_inside (B : Matrix m n ℂ) (H L : Matrix n n ℂ) (Q : Matrix r n ℂ)
    (b : inside R B) (d : inside R (Bᴴ * B - 1)) (h : inside R H)
    (l : inside R L) (q : inside R Q) : inside R (corrected B H L Q) := by
  have t : inside R (-H+(Bᴴ * B - 1)*L) :=
    fun i j => R.add_mem (R.neg_mem (h i j)) (mul_inside R d l i j)
  have e : inside R (1:Matrix n n ℂ) := by
    intro i j
    by_cases hi : i=j <;> simp [Matrix.one_apply,hi]
  have u : inside R (1+(-H+(Bᴴ * B - 1)*L)*(Bᴴ * B - 1)) :=
    fun i j => R.add_mem (e i j) (mul_inside R t d i j)
  rintro (i|i) j
  · exact mul_inside R b u i j
  · exact mul_inside R q d i j

variable {X I : Type} [Fintype I] [Fintype X]
  {S : Subring (X → ℂ)} {D : Subring ℝ} {p : ℕ}

/-- Given the entry operators for the scaled Choi projector and a
    chart of the Gram order, lift the channel coherently. Neither
    the representative U nor the catalyst must have entries in R. -/
theorem channel (U : Matrix m n ℂ) (iso : Uᴴ*U=1)
    (s : ℂ) (rs : conj s=s) (nz : s ≠ 0) (ns : s^2=Fintype.card n)
    (T : (m × (m × n)) → n → Matrix k k ℂ) (c : k → ℂ) (hc : c ≠ 0)
    (over : ∀ i j, inside R (T i j))
    (e : ∀ i l a j, T (i,(l,a)) j *ᵥ c =
      (s*density (choi U s) ((i,j),(l,a))) • c)
    (f : ∀ i l a j, (T (i,(l,a)) j)ᴴ *ᵥ c =
      conj (s*density (choi U s) ((i,j),(l,a))) • c)
    (E : Chart D S I) (loc : Local D p)
    (φ : S →+* Matrix (n × k) (n × k) ℂ)
    (star_map : ∀ x, φ (adj E x) = (φ x)ᴴ) (into : ∀ x, inside R (φ x))
    (d : S) (real : star d.val = d.val)
    (image : φ d = (replace T)ᴴ*replace T-1) :
    ∃ (J : Type) (_ : Fintype J)
      (V : Matrix (((m × (m × n)) × k) ⊕ (J × (n × k))) (n × k) ℂ),
      inside R V ∧ Vᴴ*V=1 ∧
      (∀ x : n → ℂ, V *ᵥ tensor x c =
        Sum.elim (tensor (withEnvironment U (choi U s) *ᵥ x) c) 0) ∧
      (∀ x : n → ℂ, x ≠ 0 → tensor x c ≠ 0) ∧
      (∀ i l j a, ∑ t, withEnvironment U (choi U s) (i,t) j *
        conj (withEnvironment U (choi U s) (l,t) a) = U i j * conj (U l a)) := by
  have h := choi_unit U iso s rs nz ns
  obtain ⟨l,J,fj,q,hv,act⟩ := lift_isometry (withEnvironment U (choi U s))
    (isometry_environment _ iso _ h) T c
    (by rintro ⟨i,l,a⟩ j; rw [choi_entries U s nz]; exact e _ _ _ _)
    (by rintro ⟨i,l,a⟩ j; rw [choi_entries U s nz]; exact f _ _ _ _)
    E loc φ star_map d real image
  letI := fj
  refine ⟨J,fj,_,?_,hv,act,?_,reduced_entry _ _ h⟩
  · exact correction_inside R _ _ _ _ (fun i j => over i.1 j.1 i.2 j.2)
      (image ▸ into d) (into _) (into _) (fun i j => into (q i.1) i.2 j)
  · intro x hx eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
    exact mul_ne_zero hi hj (congrFun eq (i,j))

end
end Catalytic
#print axioms Catalytic.channel
