import AbelCan
import Yields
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
open Yields
variable {d : ℕ} {γ : ℝ} {n k : ℕ} {a b : ℝ}

def scores (d : ℕ) (γ : ℝ) (f : X → ℂ) :=
  {b : ℝ | 0≤b ∧ b≤γ ∧ ∃ k : ℕ, 0<k ∧ Can d γ (copies k f) k (exp (-(k:ℝ)*b))}

def rate (d : ℕ) (γ : ℝ) (f : X → ℂ) := sSup (scores d γ f)

theorem zero_score (d : ℕ) (hg : 0<γ) (hf : mass f=1) : 0 ∈ scores d γ f := by
  refine ⟨le_rfl,hg.le,1,one_pos,?_⟩
  simpa [mass_copies,hf] using (Can.discard (d:=d) (γ:=γ) (copies 1 f) 1)

theorem rate_nn (d : ℕ) (hg : 0<γ) (hf : mass f=1) : 0 ≤ rate d γ f :=
  le_csSup ⟨γ,fun _ h => h.2.1⟩ (zero_score d hg hf)

theorem rate_le (d : ℕ) (hg : 0<γ) (hf : mass f=1) : rate d γ f≤γ :=
  csSup_le ⟨0,zero_score d hg hf⟩ (fun _ h => h.2.1)

theorem rate_upper (hg : 0<γ) (hf : mass f=1) (hk : 0<k)
    (h : Can d γ (copies k f) k a) : exp (-(k:ℝ)*rate d γ f) ≤ a := by
  obtain ⟨t,s⟩ := h.bounds hg
  rw [mass_copies,hf,one_pow,mul_one] at t
  rw [mass_copies,hf,one_pow] at s
  have pa := (exp_pos _).trans_le t
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  let b := -(log a)/(k:ℝ)
  have e : exp (-(k:ℝ)*b)=a := by
    rw [show -(k:ℝ)*b=log a by dsimp [b];field_simp,exp_log pa]
  have m : b ∈ scores d γ f := by
    refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos pa.le s)) pk.le,?_,k,hk,by rw [e];exact h⟩
    have i := (exp_le_exp.mp (t.trans_eq e.symm))
    exact le_of_mul_le_mul_left (by linarith : (k:ℝ)*b≤k*γ) pk
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_csSup ⟨γ,fun _ h => h.2.1⟩ m) (neg_nonpos.mpr pk.le))).trans_eq e

def yieldOf (d : ℕ) (hg : 0<γ) (hf : mass f=1) : Rate γ where
  attainable k a := Can d γ (copies k f) k a
  value := rate d γ f
  range := ⟨rate_nn d hg hf,rate_le d hg hf⟩
  upper _ _ := rate_upper hg hf
  approach ε pos := by
    have h : rate d γ f - ε < sSup (scores d γ f) := sub_lt_self _ pos
    obtain ⟨b,⟨hb,kb,k,hk,t⟩,hi⟩ := exists_lt_of_lt_csSup ⟨0,zero_score d hg hf⟩ h
    exact ⟨k,b,hk,⟨hb,kb⟩,hi.le,t⟩

end
end AbelPauli
#print axioms AbelPauli.rate_upper
#print axioms AbelPauli.yieldOf
