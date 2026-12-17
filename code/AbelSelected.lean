import AbelPlane
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real
open Weyl (amplitude amp_ne amp_sq)
variable {d : ℕ} {γ : ℝ}

theorem pure_scale {r : ℝ} (h : 0<r) (f : X → ℂ) : pure ((r:ℂ) • f)=pure f := by
  have t : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h.ne'
  by_cases ne : f=0
  · rw [ne,smul_zero]
  have e : amplitude ((r:ℂ) • f)=(r:ℂ)*amplitude f := by
    rw [amplitude,mass_scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le,Complex.ofReal_mul];rfl
  rw [pure,pure,if_neg (smul_ne_zero t ne),if_neg ne,Weyl.normalize,e,mul_inv_rev,
    ← smul_smul,inv_smul_smul₀ t];rfl

theorem pure_stage (A : Op X Y) (f : X → ℂ) (h : f≠0) :
    pure (A (pure f))=pure (A f) := by
  rw [show pure f=Weyl.normalize f by rw [pure,if_neg h],Weyl.normalize,map_smul,amplitude,← Complex.ofReal_inv]
  exact pure_scale (inv_pos.mpr (Real.sqrt_pos.2 (mass_pos h))) _

theorem piece_raw_cost (A : X →+ Z) (z : X) (onto : Function.Surjective A)
    (hg : 0<γ) (f : X → ℂ) :
    portion A z f * rate d γ (pure (piece A z f)) ≤
      fee γ * (mass f * rate d γ (pure f)) := by
  by_cases h : f=0
  · rw [h,portion,map_zero,(mass_zero _).mpr rfl,(mass_zero _).mpr rfl,zero_mul,zero_mul,mul_zero]
  have t := piece_cost (d:=d) A z onto hg (pure_mass f)
  rw [pure_stage _ _ h] at t
  have e : portion A z f=mass f*portion A z (pure f) := by
    conv_lhs => arg 3;rw [← pure_same f]
    rw [portion,map_smul,mass_scale,amp_sq];rfl
  rw [e,mul_assoc,mul_left_comm (fee γ)]
  exact mul_le_mul_of_nonneg_left t (mass_nonneg _)

variable (m : X →+ Y) (A : X →+ Z) (z : X)

omit [Fintype Y] in
theorem split_cost (onto : Function.Surjective A) (sub : A.ker ≤ m.ker)
    (hg : 0<γ) (f : X → ℂ) :
    portion A z f * rate d γ (pure (piece A z f)) ≤
      fee γ * (prob m f (m z) * rate d γ (pure (clip m (m z) f))) := by
  have t := piece_raw_cost (d:=d) A z onto hg (clip m (m z) f)
  rw [portion,piece_clip _ _ _ _ sub] at t
  exact t

omit [Fintype Y] [Fintype Z] in
theorem split_portion (sub : A.ker ≤ m.ker) (f : X → ℂ) :
    portion A z f ≤ prob m f (m z) := by
  have l : ∀ x,A x=A z → m x=m z := fun x hx => by
    rw [← sub_eq_zero,← map_sub]
    exact sub (show x-z∈A.ker by rw [AddMonoidHom.mem_ker,map_sub,hx,sub_self])
  rw [portion_eq,prob_sum,prob_sum]
  apply sum_le_sum;intro x _
  by_cases h : A x=A z
  · rw [if_pos h,if_pos (l x h)]
  rw [if_neg h]
  split <;> positivity

end
end AbelPauli
#print axioms AbelPauli.split_cost
#print axioms AbelPauli.split_portion
