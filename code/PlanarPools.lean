import PlanarShear
import PlanarBit
open Finset RootMoments Coherent RankTransfer
open scoped BigOperators
namespace Planar
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem scaled_pool (x : F) (f : F → ℝ) :
    (𝔼 u : Fˣ, f (u.val*x)) = 𝔼 y ∈ pool F (decide (x≠0)), f y := by
  by_cases hx : x=0
  · simp [hx,pool]
  simp only [hx,ne_eq,not_false_eq_true,decide_true,pool,if_true]
  refine expect_bij (fun u _ => u.val*x) (fun u _ => ?_) (fun u _ => rfl) ?_ ?_
  · exact mem_erase.mpr ⟨mul_ne_zero u.ne_zero hx,mem_univ _⟩
  · exact fun u _ v _ h => Units.ext (mul_right_cancel₀ hx h)
  · intro y hy
    exact ⟨Units.mk0 (y/x) (div_ne_zero (mem_erase.mp hy).1 hx),mem_univ _,
      div_mul_cancel₀ _ hx⟩

theorem pool_nonempty (F : Type) [Field F] [Fintype F] [DecidableEq F] (b : Bool) :
    (pool F b).Nonempty := by
  cases b
  · exact ⟨0,by simp [pool]⟩
  · exact ⟨1,by simp [pool]⟩

theorem paid_count (odd : ringChar F ≠ 2) {d : F} (hd : ¬IsSquare d)
    (z δ ε : F) :
    (𝔼 u : Fˣ, 𝔼 v : Fˣ, (count d z (u.val*δ) (v.val*ε):ℝ)/4) ≤
      if ε ≠ 0 then (1:ℝ)/2 else 1 := by
  let g (x y : F) := (count d z x y:ℝ)/4
  let B := decide (ε ≠ 0)
  let C := decide (δ ≠ 0)
  let P := pool F C
  let T := pool F B
  have step (u : Fˣ) : (𝔼 v : Fˣ, g (u.val*δ) (v.val*ε)) =
      (𝔼 y ∈ T, g (u.val*δ) y) := scaled_pool ε (g _)
  change (𝔼 u : Fˣ, 𝔼 v : Fˣ, g (u.val*δ) (v.val*ε)) ≤ _
  simp only [step]
  rw [scaled_pool δ (fun x => 𝔼 y ∈ T, g x y)]
  have np : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (pool_nonempty F C)
  have nt : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr (pool_nonempty F B)
  have hb : (∑ x ∈ P, ∑ y ∈ T, (count d z x y:ℝ)) ≤
      (if ε ≠ 0 then (2:ℝ) else 4)*P.card*T.card := by
    have h := RootMoments.bound odd hd z B C
    change (∑ x ∈ P, ∑ y ∈ T, count d z x y) ≤ (if B then 2 else 4)*(P.card:ℤ)*T.card at h
    by_cases e : ε=0
    · rw [if_neg (by simp [B,e])] at h
      rw [if_neg (by simp [e])]
      exact_mod_cast h
    · rw [if_pos (by simp [B,e])] at h
      rw [if_pos e]
      exact_mod_cast h
  change (𝔼 x ∈ P, 𝔼 y ∈ T, g x y) ≤ _
  simp only [expect_eq_sum_div_card,g,← Finset.sum_div]
  rw [div_le_iff₀ np,div_le_iff₀ nt,div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  split at hb <;> split <;> first | contradiction | linarith

variable (χ : AddChar F ℂ) (prim : χ.IsPrimitive)
include prim in
theorem before_avg (d z δ ε e : F) (θ : F → F → F → ℂ)
    (hθ : ∀ b D w, ‖θ b D w‖ ≤ 1) (v : F → ℂ) :
    (𝔼 ν, 𝔼 μ, ∑ E, ‖branch χ e (coeff d z δ ε θ) v E μ ν‖^2) ≤
      (count d z δ ε:ℝ)/4 * mass v := by
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  have pos : 0 < (Fintype.card F:ℝ) := by positivity
  rw [div_le_iff₀ pos,div_le_iff₀ pos]
  have b := before_shifts χ prim d z δ ε e θ hθ v
  rw [sum_comm] at b
  simp_rw [sum_comm (s:=(univ : Finset F)) (t:=(univ : Finset F)) (f:=fun (E μ : F) =>
    ‖branch χ e (coeff d z δ ε θ) v E μ _‖^2)] at b
  apply b.trans
  exact le_of_eq (by unfold mass; ring)

end
end Planar
#print axioms Planar.paid_count
#print axioms Planar.before_avg

