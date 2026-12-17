import ExactCoordinates
open Finset Real RankTransfer Amplification CubicBound
open scoped Classical
namespace Planar
noncomputable section
variable {p n k m : ℕ} [Fact p.Prime] {L : Type} [Fintype L]
local notation "F" => ZMod p
variable {x u v : Corner} {r g q ρ c : ℝ}
    {K Z H I R Ω : Type} [Fintype K] [DecidableEq K]
    [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
    [Fintype R] [Nonempty R] [Fintype Z] [Nonempty Z] [Nonempty Ω]
    {s : Schedule K (Label p)} {U : Gate K (Label p) (ZMod p) Z}
    {perm : ZMod p → Equiv.Perm (Pair (ZMod p))}
    (S : Ω → Spectrum)

def exactWindow (h : Strict (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c))
    (w : Scale (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c) x.wid m) :
    Window (wireLog F (Ctl F r m) m) x.wid :=
  resize (show wireLog F (Ctl F r m) m = baseline (dim F) r m by
    rw [wireLog,control_dim,baseline]; ring) (w.window h)

set_option maxHeartbeats 1600000 in
theorem exact_cost (odd : (2:F)≠0)
    (h : Strict (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c))
    (w : Scale (x.place u) (x.place v) (dim F) v.x r g q (decay ρ c) x.wid m)
    (hp : 0 < ρ) (hp' : ρ < 1)
    (vU : Valid s U perm) (hs : ∀ k, s.mark k 0=false)
    (G : Paths p K Z H s U)
    (design : Design F I R (control (dim F) r m) m perm)
    (law : design.Law ρ) (cap : design.Capacity u q)
    (cost : ∀ i, design.allowed u ((S i).chart u w.η) c)
    (θ : Slots K m 0 ≃ Fin k × Fin n)
    (hy : Decomposes (block p n k) L (delta 0)) :
    m*g < log (Fintype.card L) := by
  let a := exactWindow h w
  let P := fromAtlas (rectangles S) x (Ctl F r m) F m
  let J := Word K (Label p) m 0
  let T := torus p (Slots K m 0)
  obtain ⟨z,hz⟩ := select_le _ (design.average_bill law hp hp' cap c)
  let j : Design.Draw F K Z J m 0 (control (dim F) r m) :=
    (z,(1,1),(Classical.arbitrary _,Classical.arbitrary _),(0,0))
  let M := side (program s U) T (delta 0) j
  let R₀ := remove s (program s U) T (delta 0) 0 design.marks j
  have src : Fits P a.v a.η (source a.t a.H (log (Fintype.card L))) M := by
    intro i
    apply at_trial (rectangles S) x v a.hη (by linarith [a.hmax]) i M
    have re : (fun y => delta 0 (regroup p θ y)) = delta 0 := by
      funext y
      have eq : regroup p θ y=0 ↔ y=0 := by
        rw [← regroup_zero p θ,Equiv.apply_eq_iff_eq]
      simp [delta,eq]
    have t := raw_cost G (u:=v) odd (S i) a.hη θ _ hy j
    rw [re,control_dim] at t
    exact t
  have rem : Fits P a.u a.η (residual a.u a.H a.q a.m a.D a.c) R₀ := by
    intro i
    apply trial_bill (rectangles S) x u a.hη (by linarith [a.hmax]) i R₀ (exp_pos _)
    apply (design.residual_bound vU T (delta 0) j _ (cost i)
      (show CoverTest 0 c c from Or.inl ⟨rfl,le_rfl⟩)).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    change design.bill u c z ≤ exp (residual (x.place u) (weight (dim F) r m) q m
      (decay ρ c) (overhead m)/(x.place u).width)
    rw [residual,mul_div_cancel_left₀ _ (x.place u).positive.ne',← control_dim]
    exact hz.trans (by linarith [exp_pos (q*dim (Ctl F r m)-m*decay ρ c+overhead m)])
  exact Planar.exact P a.u a.v a.m a.ell a.t a.H a.r (log (Fintype.card L)) a.g a.q
    a.D a.c a.Δ a.η M R₀ a.size a.ht a.nt a.floor a.upper a.qpos a.src a.rem a.hη
    a.hmax a.small a.large src rem (exact_side hs vU.action T design.marks j)

end
end Planar
#print axioms Planar.exact_cost
