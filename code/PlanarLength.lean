import PlanarComplete
open Finset Real Filter CubicBound RankTransfer
open scoped Classical
namespace Planar
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {B δ g : ℝ} {s t n m b k : ℕ}

/-- Clear the denominator of the test fraction, then pass to a
subsequence that lies entirely in the asymptotic window. -/
def IntegralRate (B : ℝ) := ∃ s t : ℕ, 0 < t ∧ (s:ℝ)=t*B

theorem length_choice (K : Type) [Fintype K] [Nonempty K]
    (hn : 0 < n) (rate : IntegralRate B) (N : ℕ) :
    ∃ step : ℕ, 0 < step ∧ ∀ j : ℕ, 0 < j → ∃ m b : ℕ,
      N ≤ m ∧ (b:ℝ)=m*B ∧ m*Fintype.card K+b=step*j*n := by
  obtain ⟨s,t,ht,hst⟩ := rate
  refine ⟨billed K s t*(N+1),by unfold billed; positivity,?_⟩
  intro j hj
  refine ⟨n*t*((N+1)*j),n*s*((N+1)*j),?_,?_,?_⟩
  · have h₁ : N+1 ≤ (N+1)*j := Nat.le_mul_of_pos_right _ hj
    exact (Nat.le_succ N).trans (h₁.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  · push_cast
    rw [hst]
    ring
  · unfold billed
    ring

omit [Nonempty K] in
theorem gain_bound (h : m*Fintype.card K+b=k*n) (hb : (b:ℝ)=m*B)
    (ok : (Fintype.card K+B)*δ ≤ g) :
    exp (n*δ)^k ≤ exp (m*g) := by
  rw [← exp_nat_mul,exp_le_exp]
  have he : (m:ℝ)*Fintype.card K + b = k*n := by exact_mod_cast h
  rw [hb] at he
  calc
    _ = (m:ℝ)*((Fintype.card K+B)*δ) := by rw [← mul_assoc,← he,← mul_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg _)

variable {p : ℕ} [Fact p.Prime] {x u v : Corner} {r q ρ l d A c D : ℝ}
local notation "F" => ZMod p

def CubicEstimate (p n : ℕ) [Fact p.Prime] (δ : ℝ) :=
  Estimate (rays p n) (FlatAnchor.target ZMod.stdAddChar poly) (exp (n*δ))⁻¹

theorem extend (K : Type) [Fintype K] [Nonempty K]
    (odd : (2:F) ≠ 0) (hn : 0 < n)
    (test : Criteria x u v (dim F) r g q ρ l d A B c D) (rate : IntegralRate B)
    (ok : (Fintype.card K+B)*δ ≤ g)
    (build : ∀ {m b k : ℕ}, test.Ready (Fintype.card K) (Fintype.card (Label p)) m →
      (b:ℝ) = m*B → (Slots K m b ≃ Fin k × Fin n) → Nonempty (Slots K m b) →
      exp (n*δ)^k ≤ exp (m*g) → Nonempty (Scheme (block p n k) (fun _ => 0) (exp (n*δ)^k))) :
    CubicEstimate p n δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (test.eventual (Fintype.card K) (Fintype.card (Label p)))
  obtain ⟨step,hs,hl⟩ := length_choice K hn rate N
  apply conditional_fidelity odd _ (exp_pos _) step hs
  intro j hj
  apply Classical.choice
  obtain ⟨m,b,hm,hb,he⟩ := hl j hj
  have θ : Slots K m b ≃ Fin (step*j) × Fin n :=
    Fintype.equivOfCardEq (by rw [slot_count,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he])
  haveI : NeZero (step*j) := ⟨(Nat.mul_pos hs hj).ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  exact (build (hN m hm) hb θ (Nonempty.map θ.symm inferInstance) (gain_bound he hb ok))
end
end Planar
#print axioms Planar.extend
