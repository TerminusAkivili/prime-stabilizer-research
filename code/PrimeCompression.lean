import PrimeMeasurement
import PrimeMixture
import DecoderCompress
open Finset RankTransfer RegisterPath Postselect AbelPauli
open scoped Classical
namespace PrimeCircuit
noncomputable section
variable {p n m : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Module (ZMod p) Z]

open Fidelity Weyl Weyl.Decode
attribute [local instance] Gauss.dualFinite

theorem rewire (odd : (2:F)≠0) (e : X ≃ₗ[F] Y) : Mixture p (recode e.toEquiv) := by
  have h : Gate p (recode e.toEquiv) := change_gate (aff_linear e)
  apply Mixture.pure
  exact gaussian_turn odd (h.gauss ()) (fun f g => by
    simpa only [Fintype.sum_unique] using h.complete f g) (Fintype.card_congr e.toEquiv)

variable {N : ℕ}
def Hardware (p n m : ℕ) [Fact p.Prime] (a : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (K : J → Kernel (Register p n) (Register p m)),
    Mixture p K ∧ Gate p K ∧ Drift p K a

theorem Hardware.mono {a b : ℝ} (h : Hardware p n N a) (hle : a ≤ b) :
    Hardware p n N b := by
  obtain ⟨J,j,K,q,g,hk⟩ := h
  exact ⟨J,j,K,q,g,fun f hf => (hk _ hf).trans (add_le_add_right hle _)⟩

theorem trivial (odd : (2:F)≠0) (n : ℕ) : Hardware p n n 0 := by
  let e := LinearEquiv.refl (ZMod p) (Register p n)
  exact ⟨Unit,inferInstance,recode e.toEquiv,rewire odd e,
    change_gate (e:=e.toEquiv) (aff_linear e),drift_change e⟩

theorem Hardware.next (odd : (2:F)≠0) {a : ℝ} (h : Hardware p n N a) :
    Hardware p (n+1) N (err p (p^n)+a) := by
  obtain ⟨J,j,K,q,hk,t⟩ := h
  let e := headEquiv p n
  have g : Gate p (recode e.toEquiv) := change_gate (aff_linear e)
  have hc : Fintype.card (Register p n)=p^n := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  obtain ⟨d,r⟩ := decoder (Register p n) odd
  rw [hc] at r
  have v := (drift_change e).compose (r.compose t d) g
  rw [zero_add] at v
  have b : Mixture p (step p (Register p n)) :=
    Mixture.random (L:=Weyl.Decode.gate) (physical_read odd)
  exact ⟨_,_,_,(rewire odd e).seq (b.seq q),g.cascade (d.cascade hk),v⟩

theorem build (odd : (2:F)≠0) (h : N ≤ n) :
    Hardware p n N (budget p N-budget p n) := by
  induction n,h using Nat.le_induction with
  | base => rw [sub_self]; exact trivial odd N
  | succ n _ ih =>
    apply (ih.next odd).mono
    linarith [bill p n]

theorem reduce (odd : (2:F)≠0) (h : budget p N ≤ 1/8) (n : ℕ) :
    ∃ m, m ≤ N ∧ Hardware p n m (1/8) := by
  rcases le_total n N with hn|hn
  · exact ⟨n,hn,(trivial odd _).mono (by norm_num)⟩
  exact ⟨N,le_rfl,(build odd hn).mono (by linarith [budget_nn p n])⟩

/-- Lemma 6.2 with the full implementation in the common schedule syntax.
No input-dependent decision is made to choose a circuit or its output size. -/
theorem compression_circuit (odd : (2:F)≠0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, ∃ m, m ≤ N ∧
      ∃ (J : Type) (_ : Fintype J) (K : J → Kernel (Register p n) (Register p m)),
        Mixture p K ∧ Gate p K ∧ ∀ f, mass f=1 → Weyl.alpha p f ≤ 1/2 →
          (1:ℝ)/6 ≤ ∑ j, retained p (act (K j) f) := by
  obtain ⟨N,hN,h⟩ := cutoff p
  refine ⟨N,hN,fun n => ?_⟩
  obtain ⟨m,hm,J,j,K,q,hk,hd⟩ := reduce odd h n
  exact ⟨m,hm,J,j,K,q,hk,fun _ hf ha => retained_lower hk hd hf ha⟩

end
end PrimeCircuit
#print axioms PrimeCircuit.compression_circuit
