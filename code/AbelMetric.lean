import AbelGap
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Weyl (residual)
open Real

theorem fourth_lower (f : X → ℂ) : best f ^ 4 ≤ alpha f := by
  obtain ⟨g,hg,hu,e⟩ := (attained f).1
  obtain ⟨l⟩ := has_lift (isotropic hg.1)
  obtain ⟨w,t⟩ := l.on_ray f hg.self_dual hg le_rfl hu
  have a : best f ^2 ≤ ∑ z, mass (l.proj z f)^2 := by
    rw [← e,t]
    exact single_le_sum (f:=fun z => mass (l.proj z f)^2) (fun _ _ => sq_nonneg _) (mem_univ w)
  have d : 0 < (Fintype.card X:ℝ) := by positivity
  have u : (Fintype.card X:ℝ) * best f^2 ≤ ∑ v : modes g, energy f v := by
    rw [← l.collision,hg.size]; exact mul_le_mul_of_nonneg_left a d.le
  have v := sum_mul_sq_le_sq_mul_sq univ (fun _ : modes g => (1:ℝ)) (fun z => energy f z)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hg.size] at v
  have s := smaller (modes g) (fun v => energy f v ^ 2) (fun _ => sq_nonneg _)
  have h := (pow_le_pow_left₀ (mul_nonneg d.le (sq_nonneg _)) u 2).trans
    (v.trans (mul_le_mul_of_nonneg_left s d.le))
  rw [alpha,le_div_iff₀ d]
  apply le_of_mul_le_mul_left _ d
  convert h using 1
  ring

theorem compare_upper (hf : mass f=1) : 1-alpha f ≤ 4*dist f := by
  have hx := fourth_lower f
  have t : 0 ≤ ((best f)^2+2*best f+3)*(1-best f)^2 :=
    mul_nonneg (by have := best_nn f; positivity) (sq_nonneg _)
  unfold dist
  linarith

theorem metric {d : ℕ} (hd : 2 ≤ d) (h : ∀ x : X, d • x=0) (hf : mass f=1) :
    sin (π/d)^2/16 * dist f ≤ 1-alpha f ∧ 1-alpha f ≤ 8*dist f := by
  letI : NeZero d := ⟨by omega⟩
  exact ⟨compare hd h hf,by linarith [compare_upper hf,(dist_range hf).1]⟩

theorem pure_gap (hf : mass f=1) : alpha f=1 ↔ Ray f := by
  have h : ∀ x : X, (2*Fintype.card X) • x = 0 := by
    intro x
    rw [mul_smul,card_nsmul_eq_zero,smul_zero]
  have hd : 2 ≤ 2*Fintype.card X := Nat.le_mul_of_pos_right _ Fintype.card_pos
  rw [← ray_iff hf]
  have t := metric hd h hf
  have hp : 0 < sin (π/(↑(2*Fintype.card X:ℕ)))^2/16 := gap_pos hd
  constructor
  · intro e
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [t.1]) hp) (dist_range hf).1
  · intro e
    linarith [t.2,alpha_le hf]

end
end AbelPauli
#print axioms AbelPauli.metric
#print axioms AbelPauli.pure_gap
