import AbelRecords
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real Yields
variable {d : ℕ} {γ : ℝ} {J : Type} [Fintype J] {V : J → Type} [∀ j,Fintype (V j)]
  [∀ j,AddCommGroup (V j)] {t : ℕ}

def saving (d : ℕ) (γ : ℝ) (f : X → ℂ) := 1-exp (-rate d γ f)

theorem save_nn (d : ℕ) (hg : 0 < γ) (hf : mass f=1) : 0 ≤ saving d γ f :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (rate_nn d hg hf)))

theorem save_le (d : ℕ) (γ : ℝ) (f : X → ℂ) : saving d γ f ≤ rate d γ f := by
  unfold saving;linarith [add_one_le_exp (-rate d γ f)]

def fee (γ : ℝ) := γ/(1-exp (-γ))

theorem discount (hg : 0<γ) : 0<1-exp (-γ) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hg))

theorem fee_pos (hg : 0<γ) : 0 < fee γ := div_pos hg (discount hg)

theorem rate_save (d : ℕ) (hg : 0<γ) (hf : mass f=1) :
    rate d γ f ≤ fee γ * saving d γ f := by
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (discount hg),mul_comm]
  exact chord _ (rate_nn d hg hf) (rate_le d hg hf)

theorem Channel.savings (D : Channel X J V) (d : ℕ) (hg : 0<γ) (hf : mass f=1) :
    (∑ j,D.prob f j * saving d γ (D.out f j)) ≤ saving d γ f := by
  have r : Repeatable (yieldOf d hg hf)
      (fun j => yieldOf d hg (D.out_mass f j)) (D.prob f) 1 := by
    intro b k _ ok R _
    rw [one_mul]
    exact D.independent f b k ok R
  have z := Yields.records _ _ _ 1 one_pos (fun _ => mass_nonneg _) (D.prob_sum hf) r
  let m := ∑ j,D.prob f j * exp (-rate d γ (D.out f j))
  have p : 0<m := by
    obtain ⟨i,hi⟩ : ∃ j,0<D.prob f j := by
      by_contra! k
      have h := sum_nonpos (s:=univ) (fun j _ => k j)
      rw [D.prob_sum hf] at h;norm_num at h
    exact sum_pos' (fun j _ => mul_nonneg (mass_nonneg _) (exp_pos _).le)
      ⟨i,mem_univ _,mul_pos hi (exp_pos _)⟩
  change -log m ≤ ↑(1:ℕ) * rate d γ f at z
  rw [Nat.cast_one,one_mul] at z
  unfold saving
  simp only [mul_sub,mul_one,sum_sub_distrib,D.prob_sum hf]
  exact sub_le_sub_left ((exp_le_exp.mpr (show -rate d γ f ≤ log m by linarith)).trans_eq
    (exp_log p)) _

theorem Channel.rate_mean (D : Channel X J V) (d : ℕ) (hg : 0<γ) (hf : mass f=1) :
    (∑ j,D.prob f j * rate d γ (D.out f j)) ≤ fee γ * rate d γ f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((D.savings d hg hf).trans (save_le _ _ _)) (fee_pos hg).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rate_save d hg (D.out_mass f j)) (mass_nonneg _)

theorem rate_copies (d : ℕ) (hg : 0 < γ) (hf : mass f=1) (ht : 0<t) :
    rate d γ (copies t f) ≤ t * rate d γ f :=
  Yields.regroup (yieldOf d hg hf)
    (yieldOf d hg (show mass (copies t f)=1 by rw [mass_copies,hf,one_pow])) t ht
    (fun n _ h => (Can.flatten (k':=n) h).raise (le_mul_of_one_le_left (Nat.zero_le _) ht))

end
end AbelPauli
#print axioms AbelPauli.Channel.savings
#print axioms AbelPauli.Channel.rate_mean
#print axioms AbelPauli.rate_copies
