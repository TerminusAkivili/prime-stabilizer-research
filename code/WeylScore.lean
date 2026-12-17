import WeylTensor
import FidelityCompose

/- Probability-weighted output moment. At a zero branch it is
zero. The scaling law below needs no nonvanishing premise. -/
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

variable (p) in
def score (f : X → ℂ) := mass f * alpha p (normalize f)

variable (p) in
theorem normalized (f : X → ℂ) : alpha p f = mass f ^ 4 * alpha p (normalize f) := by
  have h := alpha_scale p (normalize f) (amplitude f)
  rwa [restore,amp_sq] at h

variable (p) in
theorem score_alpha (f : X → ℂ) : alpha p f = mass f ^ 3 * score p f := by
  rw [score,← mul_assoc,← pow_succ]
  exact normalized p f

variable (p) in
theorem score_unit (hf : mass f=1) : score p f = alpha p f := by
  rw [score_alpha p f,hf,one_pow,one_mul]

variable (p) in
theorem score_scale (c : ℂ) (f : X → ℂ) : score p (c • f) = ‖c‖^2 * score p f := by
  by_cases hc : c=0
  · simp [hc,score,mass]
  by_cases hn : f=0
  · simp [hn,score,mass]
  have hh : mass (c • f) ≠ 0 := mt (mass_zero _).mp (smul_ne_zero hc hn)
  apply mul_left_cancel₀ (pow_ne_zero 3 hh)
  rw [← score_alpha,alpha_scale,score_alpha p f,mass_scale]
  ring

variable (p) in
theorem normalized_le (f : X → ℂ) : alpha p (normalize f) ≤ 1 := by
  by_cases hn : f=0
  · subst f
    simp [normalize,alpha,energy,coeff,bracket]
  exact alpha_le p (unit hn)

variable (p) in
theorem normalized_unit (hf : mass f=1) : alpha p (normalize f) = alpha p f := by
  have e := score_unit p hf
  rwa [score,hf,one_mul] at e

omit [AddCommGroup X] [Module (ZMod p) X] in
theorem mass_normalized (f : X → ℂ) : mass f * mass (normalize f) = mass f := by
  by_cases hn : f=0
  · simp [hn,mass]
  rw [unit hn,mul_one]

variable {I J : Type} [Fintype I] [Fintype J] {a : ℝ}

variable (p) in
def Drift (K : I → Kernel X Y) (a : ℝ) :=
  ∀ f, mass f=1 → (∑ i, score p (act (K i) f)) ≤ alpha p f + a

theorem Drift.all {K : I → Kernel X Y} (h : Drift p K a) (f : X → ℂ) :
    (∑ i, score p (act (K i) f)) ≤ score p f + mass f*a := by
  by_cases hn : f=0
  · simp [hn,act,score,mass]
  have e := mul_le_mul_of_nonneg_left (h (normalize f) (unit hn)) (mass_nonneg f)
  rw [mul_add,Finset.mul_sum] at e
  refine le_trans (le_of_eq ?_) e
  refine sum_congr rfl (fun i _ => ?_)
  have he := score_scale p (amplitude f) (act (K i) (normalize f))
  rwa [← act_scale,restore,amp_sq] at he

variable {Z : Type} [AddCommGroup Z] [Module (ZMod p) Z] [Fintype Z] {b : ℝ}

theorem Drift.compose {K : I → Kernel X Y} {M : J → Kernel Y Z}
    (h : Drift p K a) (g : Drift p M b) (t : Gate p K) :
    Drift p (cascade K M) (a+b) := by
  intro f hf
  rw [Fintype.sum_prod_type]
  simp only [act_cascade]
  apply (sum_le_sum (s:=univ) (fun i _ => g.all (act (K i) f))).trans
  rw [sum_add_distrib,← Finset.sum_mul,t.conserves,hf,one_mul,← add_assoc]
  exact add_le_add_left (h _ hf) _

theorem drift_change (e : X ≃ₗ[F] Y) : Drift p (recode e.toEquiv) 0 := by
  intro f hf
  have eq : mass (f ∘ e.symm) = 1 := (mass_move e.toEquiv
    (g:=f ∘ e.symm) (f:=f) (fun x => by simp)).trans hf
  rw [Fintype.sum_unique,act_recode,add_zero]
  change score p (f ∘ e.symm) ≤ _
  rw [score_unit p eq,alpha_change]

end
end Weyl
#print axioms Weyl.Drift.compose
