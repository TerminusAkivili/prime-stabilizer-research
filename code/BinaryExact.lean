import BinarySwap
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar FlatAnchor
open CubicBound (Samples poly)
variable {n k h m b : ℕ} {I L : Type} [Fintype I] [Fintype L]
local notation "P₀" => (shearPaths 2)
local notation "s₀" => (one 2)
local notation "U₀" => (simpleGate 2)
open Amplification Real Filter
variable {x u v : Corner} {r g δ : ℝ} {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
theorem delta_packet (h : Decomposes (dict (Samples 2 n)) L (cubics 2 n)) (k : ℕ) :
    Decomposes (packet n k) (Fin k → L) (delta 0) := by
  let A := FlatAnchor.image χ poly (dict (Samples 2 n))
  have h₀ : Decomposes A L (delta 0) := by
    obtain ⟨w,hw,e⟩ := dictionary χ poly _ h
    let a : ℂ := Fintype.card (Samples 2 n)
    have ha : a ≠ 0 := by unfold a; exact_mod_cast (Fintype.card_pos (α:=Samples 2 n)).ne'
    refine ⟨fun i => a⁻¹ • w i,fun i => FlatAnchor.scale χ poly scales _ _ (hw i),?_⟩
    rw [← Finset.smul_sum,e]
    funext t
    rw [Pi.smul_apply,smul_eq_mul,prepared]
    exact inv_mul_cancel_left₀ ha _
  have e : copies k (delta (0 : Samples 2 n)) = delta 0 := by
    funext x
    by_cases h : x=0
    · simp [h,copies,delta]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [copies,prod_eq_zero (mem_univ i) (show delta 0 (x i)=0 from if_neg hi)]
    simp [delta,h]
  rw [← e]
  exact decomposition_copies A k _ (closed k) _ h₀

def ExactRate (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L], Decomposes (dict (Samples 2 n)) L (cubics 2 n) →
    exp (n*δ) ≤ Fintype.card L

theorem exact_extend {q ρ c : ℝ}
    (h : Strict (x.place u) (x.place v) (dim B) v.x r g q (decay ρ c))
    (ok : Fintype.card Unit * δ ≤ g)
    (build : ∀ {m k : ℕ} {L : Type} [Fintype L],
      Scale (x.place u) (x.place v) (dim B) v.x r g q (decay ρ c) x.wid m →
      (Slots Unit m 0 ≃ Fin k × Fin n) →
      Decomposes (packet n k) L (delta 0) → m*g < log (Fintype.card L)) :
    ExactRate n δ := by
  intro L _ hL
  haveI : Nonempty L := by
    obtain ⟨z⟩ := delta_nonempty (delta_packet hL 1)
    exact ⟨z 0⟩
  by_cases hn : n=0
  · have : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
    simpa [hn] using this
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.scales x.wid)
  let m := n*(N+1)
  let k := Fintype.card Unit*(N+1)
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have hm : N ≤ m := (Nat.le_succ N).trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  have he : m*Fintype.card Unit = k*n := by unfold m k; ring
  let θ : Slots Unit m 0 ≃ Fin k × Fin n := Fintype.equivOfCardEq
    (by rw [slot_count,add_zero,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he])
  have hcost := build (hN m hm).some θ (delta_packet hL k)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at hcost
  rw [← le_log_iff_exp_le (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  apply le_trans _ hcost.le
  have hr : (m:ℝ)*Fintype.card Unit=k*n := by exact_mod_cast he
  rw [← mul_assoc,← hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg _)


end
end Binary
#print axioms Binary.delta_packet
#print axioms Binary.exact_extend
