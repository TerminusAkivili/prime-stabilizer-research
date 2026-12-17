import ExactWindow
open Finset Real Filter RankTransfer Amplification CubicBound
open scoped Classical
namespace Planar
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
    {x u v : Corner} {r g δ q c ρ : ℝ}
local notation "F" => ZMod p

def ExactCubic (p n : ℕ) [Fact p.Prime] (δ : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L], Decomposes (rays p n) L (cubics p n) →
    exp (n*δ) ≤ Fintype.card L

theorem exact_extend (K : Type) [Fintype K] [Nonempty K]
    (h : Strict (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c))
    (ok : Fintype.card K * δ ≤ g)
    (build : ∀ {m k : ℕ} {L : Type} [Fintype L],
      Scale (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c) x.wid m →
      (Slots K m 0 ≃ Fin k × Fin n) →
      Decomposes (block p n k) L (delta 0) → m*g < log (Fintype.card L)) :
    ExactCubic p n δ := by
  intro L _ hL
  haveI : Nonempty L := by
    obtain ⟨z⟩ := delta_nonempty (delta_decomp hL 1)
    exact ⟨z 0⟩
  by_cases hn : n=0
  · have : (1:ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos
    simpa [hn] using this
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.scales x.wid)
  let m := n*(N+1)
  let k := Fintype.card K*(N+1)
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have hm : N ≤ m := (Nat.le_succ N).trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  have he : m*Fintype.card K = k*n := by unfold m k; ring
  let θ : Slots K m 0 ≃ Fin k × Fin n := Fintype.equivOfCardEq
    (by rw [slot_count,add_zero,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he])
  have hcost := build (hN m hm).some θ (delta_decomp hL k)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at hcost
  rw [← le_log_iff_exp_le (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  apply le_trans _ hcost.le
  have hr : (m:ℝ)*Fintype.card K=k*n := by exact_mod_cast he
  rw [← mul_assoc,← hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg _)

def ExactTest (p : ℕ) (x u v : Corner) (r g q ρ c : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ Strict (x.place u) (x.place v) (log p) v.x r g q (decay ρ c)

def ExactShear (p : ℕ) (x u v : Corner) (r g : ℝ) :=
  ExactTest p x u v r g 1 (2/p) (shearSaving u (log p))

def ExactResidue (p : ℕ) (x u v : Corner) (r g : ℝ) :=
  ExactTest p x u v r g (Design.multiple u) (coin p) (swapSaving u (log p))

theorem exact_shear (graph : Graphs S p) (odd : (2:F)≠0)
    (test : ExactShear p x u v r g) (ok : δ ≤ g) :
    ExactCubic p n δ := by
  have h : Strict (x.place u) (x.place v) (dim F) v.x r g 1
      (decay (2/(Fintype.card F:ℝ)) (shearSaving u (dim F))) := by
    simpa [ZMod.card] using test.2.2
  apply exact_extend Unit h (by simpa using ok)
  intro m k L _ w θ decomp
  exact exact_cost S odd h w (by simpa [ZMod.card] using test.1)
    (by simpa [ZMod.card] using test.2.1) (simple_valid p) (by simp [one,wide])
    (shearPaths p) (Design.byDiff F _ m) (Design.differences_law odd)
    (Design.differences_cap F _ m u) (fun i => byDiff_cost _ _ m (graph i u _ w.hη)) θ decomp

set_option maxHeartbeats 1000000 in
include S in
theorem exact_residue (odd : (2:F)≠0) (test : ExactResidue p x u v r g)
    (ok : 5*δ ≤ g) : ExactCubic p n δ := by
  have h : Strict (x.place u) (x.place v) (dim F) v.x r g (Design.multiple u)
      (decay (coin (Fintype.card F)) (swapSaving u (dim F))) := by
    simpa [ZMod.card] using test.2.2
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (char_ne_two odd)
  apply exact_extend (Fin 5) h (by simpa using ok)
  intro m k L _ w θ decomp
  exact exact_cost S odd h w (by simpa [ZMod.card] using test.1)
    (by simpa [ZMod.card] using test.2.1) (Switch.valid odd (char_ne_two odd) hz)
    (by simp [five,wide,thin]) (Switch.fivePaths z) (Design.byOrder z _ m)
    (Design.ordered_law odd (char_ne_two odd) hz)
    (Design.ordered_cap z _ m u) (fun _ => byOrder_cost _ z _ m) θ decomp
end
end Planar
#print axioms Planar.exact_shear
#print axioms Planar.exact_residue
