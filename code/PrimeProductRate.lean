import DecoderCompress
import FidelityAnchor

/- Amplify each block until its fourth moment crosses the threshold.
This way blocks of unrelated dimensions need not be placed in the
same batch. The bounded overhead is removed before tensoring. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open Real
variable {θ δ : ℝ}

theorem batch {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) :
    ∃ k : ℕ, 0 < k ∧ a^k ≤ 1/2 ∧ k*(1-a) ≤ 1+log 2 := by
  let x := log 2 / (1-a)
  have h : 0 < 1-a := by linarith
  have hp : 0 < x := div_pos (log_pos (by norm_num)) h
  refine ⟨⌈x⌉₊,Nat.ceil_pos.mpr hp,?_,?_⟩
  · have b : a ≤ exp (a-1) := by linarith [add_one_le_exp (a-1)]
    refine (pow_le_pow_left₀ ha b _).trans ?_
    have t : log 2 ≤ ⌈x⌉₊*(1-a) := (div_le_iff₀ h).mp (Nat.le_ceil x)
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr (show (⌈x⌉₊:ℝ)*(a-1) ≤ -log 2 by linarith)).trans
      (by rw [exp_neg,exp_log (by norm_num),one_div])
  have e := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hp.le).le h.le
  have y : x*(1-a)=log 2 := div_mul_cancel₀ _ h.ne'
  linarith

def constant (p : ℕ) (θ : ℝ) := -log θ * gap p / (1+log 2)

theorem constant_pos (p : ℕ) [Fact p.Prime] (ht : 0 < θ) (h : θ < 1) :
    0 < constant p θ :=
  div_pos (mul_pos (neg_pos.mpr (log_neg ht h)) (gap_pos _))
    (add_pos one_pos (log_pos (by norm_num)))

theorem one_factor (odd : (2:F) ≠ 0) (ht : 0 < θ) (h : θ < 1)
    (all : ∀ n, ∀ f : Register p n → ℂ, mass f=1 → alpha p f ≤ 1/2 → Stable p δ f θ)
    (hf : mass f=1) :
    Stable p δ f (exp (-(constant p θ*distance p f))) := by
  have cmp := compare odd hf
  rcases (alpha_le p hf).eq_or_lt with he|he
  · have hz : distance p f = 0 := by
      rw [he,sub_self] at cmp
      exact le_antisymm (nonpos_of_mul_nonpos_right cmp (gap_pos _)) (distance_nn odd hf)
    rw [hz,mul_zero,neg_zero,exp_zero]
    exact (Stable.trivial p δ f).mono hf.le
  obtain ⟨k,hk,ha,hb⟩ := batch (alpha_nn p f) he
  apply Stable.unwrap hk (exp_pos _)
  have t := transport all (f:=copies k f) (by rw [mass_copies,hf,one_pow])
    (by rwa [alpha_copies p f k hk])
  apply t.mono
  rw [← exp_nat_mul,← log_le_iff_le_exp ht]
  have h₁ := (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg k)).trans hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (neg_pos.mpr (log_neg ht h)).le
  have h₃ : 0 < 1+log 2 := add_pos one_pos (log_pos (by norm_num))
  unfold constant
  field_simp
  linarith

variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)]

omit [∀ i, Module (ZMod p) (V i)] [∀ i, AddCommGroup (V i)] in
theorem joint_mass (u : ∀ i, V i → ℂ) :
    mass (joint u) = ∏ i, mass (u i) := by
  simp only [mass,joint,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (κ:=V) (fun i x => ‖u i x‖^2)).symm

theorem product_rate (odd : (2:F)≠0) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] (V : I → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
      (u : ∀ i, V i → ℂ), (∀ i, mass (u i)=1) →
      Stable p δ (joint u) (exp (-(c*∑ i, distance p (u i)))) := by
  obtain ⟨θ,ht,h,all⟩ := compressed odd hd
  refine ⟨constant p θ,constant_pos _ ht h,?_⟩
  intro I _ V _ _ _ u hf
  have e := Stable.joint_bound (fun i => one_factor odd ht h all (hf i))
  rwa [← exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum] at e

end
end Weyl
#print axioms Weyl.product_rate
