import DecoderDrift

/- Telescope the one-step estimate. The record space, all kernels
and the final dimension are chosen before the input is supplied. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier

open Real
variable {N n : ℕ}

def budget (p n : ℕ) : ℝ := 4*err p (p^n)

theorem budget_nn (p n : ℕ) : 0 ≤ budget p n := by unfold budget err; positivity

theorem bill (p n : ℕ) [Fact p.Prime] :
    budget p (n+1) + err p (p^n) ≤ budget p n := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hs : 4 ≤ 3*√(p:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith
  unfold budget
  have e : err p (p^(n+1)) = err p (p^n)/√(p:ℝ) := by
    unfold err
    rw [pow_succ p n,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),div_div]
  rw [e]
  have h : 0 ≤ err p (p^n) := by unfold err; positivity
  rw [← mul_div_assoc,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs h]

theorem cutoff (p : ℕ) [Fact p.Prime] : ∃ N : ℕ, 1 ≤ N ∧ budget p N ≤ 1/8 := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((32*(4+(p:ℝ)^4))^2) hp
  refine ⟨n+1,by omega,?_⟩
  have h : 32*(4+(p:ℝ)^4) ≤ √((p:ℝ)^(n+1)) :=
    (le_sqrt (by positivity) (by positivity)).mpr (hn.le.trans
      (pow_le_pow_right₀ hp.le (Nat.le_succ _)))
  unfold budget err
  rw [Nat.cast_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def Chain (p n m : ℕ) [Fact p.Prime] (a : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (K : J → Kernel (Register p n) (Register p m)),
    Gate p K ∧ Drift p K a

theorem Chain.mono {a b : ℝ} (h : Chain p n N a) (hle : a ≤ b) : Chain p n N b := by
  obtain ⟨J,j,K,g,hk⟩ := h
  exact ⟨J,j,K,g,fun f hf => (hk _ hf).trans (add_le_add_right hle _)⟩

theorem Chain.id (p n : ℕ) [Fact p.Prime] : Chain p n n 0 := by
  let e := LinearEquiv.refl (ZMod p) (Register p n)
  exact ⟨Unit,inferInstance,recode e.toEquiv,
    change_gate (e:=e.toEquiv) (aff_linear e),drift_change e⟩

theorem Chain.next (odd : (2:F)≠0) {a : ℝ} (h : Chain p n N a) :
    Chain p (n+1) N (err p (p^n)+a) := by
  obtain ⟨J,j,K,hk,t⟩ := h
  let e := headEquiv p n
  have g : Gate p (recode e.toEquiv) := change_gate (aff_linear e)
  have hc : Fintype.card (Register p n)=p^n := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  obtain ⟨d,r⟩ := decoder (Register p n) odd
  rw [hc] at r
  have v := (drift_change e).compose (r.compose t d) g
  rw [zero_add] at v
  exact ⟨_,_,_,g.cascade (d.cascade hk),v⟩

theorem chain (odd : (2:F)≠0) (h : N ≤ n) :
    Chain p n N (budget p N-budget p n) := by
  induction n,h using Nat.le_induction with
  | base => rw [sub_self]; exact Chain.id p N
  | succ n _ ih =>
    apply (ih.next odd).mono
    linarith [bill p n]

theorem reduce (odd : (2:F)≠0) (h : budget p N ≤ 1/8) (n : ℕ) :
    ∃ m, m ≤ N ∧ Chain p n m (1/8) := by
  rcases le_total n N with hn|hn
  · exact ⟨n,hn,(Chain.id _ _).mono (by norm_num)⟩
  exact ⟨N,le_rfl,(chain odd hn).mono (by linarith [budget_nn p n])⟩

end
end Weyl.Decode
#print axioms Weyl.Decode.reduce
