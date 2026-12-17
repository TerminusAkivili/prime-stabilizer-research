import AbelTransport
import AbelGather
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

variable {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]

theorem grouped_score (h : Can d γ (copies k f) k (exp (-(k:ℝ)*a))) (hf : mass f=1)
    (hk : k∣n) : Can d γ (copies n f) n (exp (-(n:ℝ)*a)) := by
  have t := h.groups hf (Fin n)
  rw [Fintype.card_fin,← exp_nat_mul] at t
  have e : (↑(n/k):ℝ)*(-(k:ℝ)*a) = -(n:ℝ)*a := by
    have k0 : (k:ℝ)*(↑(n/k):ℝ)=n := by exact_mod_cast Nat.mul_div_cancel' hk
    linear_combination -a*k0
  rw [e] at t
  convert t using 1

theorem regrouped_score (u : ∀ i,V i → ℂ) (hu : ∀ i,mass (u i)=1)
    (k : I → ℕ) (b : I → ℝ) (h : ∀ i,Can d γ (copies (k i) (u i)) (k i) (exp (-(k i:ℝ)*b i)))
    (n : ℕ) (hn : ∀ i,k i∣n) :
    Can d γ (copies n (joint u)) (∑ _ : I,n) ((exp (-(∑ i,b i)))^n) := by
  have t := Can.stack I (fun i => Fin n → V i) (fun i => copies n (u i)) (fun _ => n)
    (fun i => exp (-(n:ℝ)*b i)) (fun i => grouped_score (h i) (hu i) (hn i))
  rw [← exp_sum,← mul_sum,neg_mul,← mul_neg,exp_nat_mul] at t
  exact t.pull (transpose I V n) (transpose_copies u n)

theorem Bound.power_back (hf : Bound (copies n f) (a^n)) (hn : 0<n) (ha : 0≤a) :
    Bound f a := by
  intro L _ y hy
  have t := hf _ _ (decomposition_copies _ _ _ (dict_copies X n) y hy)
  rw [bracket_copies,mass_copies,norm_pow,← pow_mul,mul_comm n 2,pow_mul,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,← mul_pow,← mul_pow] at t
  exact (pow_le_pow_iff_left₀ (sq_nonneg _) (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) ha) (mass_nonneg _)) hn.ne').mp t

theorem block_bound (hd : 2≤d) (anchor : ApproxInput d) (u : ∀ i,V i → ℂ)
    (hu : ∀ i,mass (u i)=1) :
    Bound (joint u) (exp (-(∑ i, rate d (discountRate d) (u i)))) := by
  let γ := discountRate d
  have hg : 0<γ := discount_pos hd
  have low (ε : ℝ) (he : 0<ε) :
      Bound (joint u) (exp (-(∑ i, (rate d γ (u i)-ε)))) := by
    choose k b h using fun i => (yieldOf d hg (hu i)).approach ε he
    let N := ∏ i,k i
    have hN : 0<N := prod_pos (fun i _ => (h i).1)
    have r := regrouped_score u hu k b (d:=d) (γ:=γ) (fun i => (h i).2.2.2)
      N (fun i => dvd_prod_of_mem k (mem_univ i))
    exact ((r.estimate hd anchor).power_back hN (exp_pos _).le).mono
      (exp_le_exp.mpr (neg_le_neg (sum_le_sum fun i _ => (h i).2.2.1)))
  intro L _ y hy
  let F (ε : ℝ) := (Fintype.card L:ℝ)*exp (-(∑ i, (rate d γ (u i)-ε)))*mass y
  have cont : Continuous F := by unfold F; fun_prop
  by_contra! bad
  let W := {ε | F ε < ‖bracket (joint u) y‖^2}
  have op : IsOpen W := isOpen_lt cont continuous_const
  have z : (0:ℝ) ∈ W := by simpa [W,F,γ] using bad
  obtain ⟨r,hr,v⟩ := Metric.isOpen_iff.mp op 0 z
  have hit : r/2 ∈ W := v (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,
    abs_of_pos (by positivity : 0 < r/2)];linarith)
  exact not_lt.mpr (low _ (by positivity : 0<r/2) L y hy) hit

end
end AbelPauli
#print axioms AbelPauli.regrouped_score
#print axioms AbelPauli.block_bound
