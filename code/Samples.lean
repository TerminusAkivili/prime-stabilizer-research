import Rectangle
open RankTransfer Finset Real ComplexConjugate

namespace Amplification
noncomputable section
variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

theorem add_mass (x y : I → ℂ) : mass (x+y) =
    mass x + mass y + 2*(bracket x y).re := by
  have e := distance_eq x (-y)
  simp [distanceSq,bracket,mass,Finset.sum_neg_distrib] at e
  simpa [bracket,mass] using e

theorem times (x : I → ℂ) (a : ℂ) : mass (a • x) = ‖a‖^2 * mass x := by
  simp [mass,mul_pow,← Finset.mul_sum]

theorem favorable [Nonempty J] (x : I → ℂ) (f : J → I → ℂ) (mean : ∑ j, f j = 0) :
    ∃ j, (bracket x (f j)).re ≤ 0 := by
  by_contra! h
  have pos := sum_pos (s:=univ) (fun j _ => h j) univ_nonempty
  rw [← Complex.re_sum] at pos
  have eq : ∑ j, bracket x (f j)=0 := by
    unfold bracket
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum,← Finset.sum_apply,mean]
    simp
  simp [eq] at pos

theorem choose_samples [Nonempty J] (f : J → I → ℂ) (mean : ∑ j, f j = 0) (B : ℝ)
    (bound : ∀ j, mass (f j) ≤ B) (n : ℕ) :
    ∃ a : Fin n → J, mass (∑ i, f (a i)) ≤ n*B := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [mass]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨j,hj⟩ := favorable (∑ i, f (a i)) f mean
    refine ⟨Fin.cons j a,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [add_comm,add_mass,Nat.cast_succ]
    linarith [bound j]

/-- The target coefficient is fixed in each summand. f is the error
    left after subtracting that exact target. -/
theorem average [Nonempty J] (A : Set (I → ℂ)) (x : I → ℂ)
    (scaled : ∀ a : ℂ, ∀ y ∈ A, a • y ∈ A)
    (f : J → I → ℂ) (mean : ∑ j, f j = 0) (B : ℝ)
    (bound : ∀ j, mass (f j) ≤ B)
    (rank : ∀ j, Decomposes A K (x+f j))
    (pivot : I) (fixed : ∀ j, f j pivot = 0) (n : ℕ)
    (hn : 0 < n) (many : 100*B ≤ n) :
    ∃ y : I → ℂ, y pivot=x pivot ∧ distanceSq y x ≤ 1/100 ∧
       Decomposes A (Fin n × K) y := by
  obtain ⟨a,ha⟩ := choose_samples f mean B bound n
  choose g hg eq using rank
  let d := ∑ i, f (a i)
  let z := (n:ℂ)⁻¹
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨x+z • d,by simp [d,fixed,Finset.sum_apply],?_,?_⟩
  · rw [distanceSq,add_sub_cancel_left,times]
    have ze : ‖z‖ = (n:ℝ)⁻¹ := by simp [z]
    rw [ze,inv_pow,inv_mul_le_iff₀ (by positivity)]
    dsimp [d]
    nlinarith
  · refine ⟨fun ij => z • g (a ij.1) ij.2,
        fun ij => scaled _ _ (hg _ _),?_⟩
    simp only [Fintype.sum_prod_type,← Finset.smul_sum,eq,sum_add_distrib,
      sum_const,card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_add,smul_smul,show z*n=1 from inv_mul_cancel₀ ne,one_smul]

end
end Amplification

