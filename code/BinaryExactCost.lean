import BinaryExact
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
open Amplification Real
variable {x u v : Corner} {r g δ : ℝ} {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
set_option maxHeartbeats 1600000 in
theorem exact_cost {q ρ c : ℝ}
    (h : Strict (x.place u) (x.place v) (dim B) v.x r g q (decay ρ c))
    (w : Scale (x.place u) (x.place v) (dim B) v.x r g q (decay ρ c) x.wid m)
    (hp : 0 < ρ) (hp' : ρ < 1)
    (design : Design B (Controls B (control (dim B) r m)) (Controls B (control (dim B) r m))
      (control (dim B) r m) m shearMap)
    (law : design.Law ρ) (cap : design.Capacity u q)
    (cost : ∀ i, design.allowed u ((S i).chart u w.η) c)
    (θ : Slots Unit m 0 ≃ Fin k × Fin n)
    (hy : Decomposes (packet n k) L (delta 0)) :
    m*g < log (Fintype.card L) := by
  have vU := simple_valid 2
  have hs : ∀ k,(s₀).mark k 0=false := by simp [Planar.one,wide]
  let a := exactWindow (p:=2) h w
  let P := fromAtlas (rectangles S) x (Ctl B r m) B m
  let J := Word Unit (Planar.Label 2) m 0
  let T := torus 2 (Slots Unit m 0)
  obtain ⟨z,hz⟩ := select_le _ (design.average_bill law hp hp' cap c)
  let j : Design.Draw B Unit Unit J m 0 (control (dim B) r m) :=
    (z,(1,1),(Classical.arbitrary _,Classical.arbitrary _),(0,0))
  let M := side (program s₀ U₀) T (delta 0) j
  let R₀ := Planar.remove s₀ (program s₀ U₀) T (delta 0) 0 design.marks j
  have src : Fits P a.v a.η (source a.t a.H (log (Fintype.card L))) M := by
    intro i
    apply at_trial (rectangles S) x v a.hη (by linarith [a.hmax]) i M
    have re : (fun y => delta 0 (regroup 2 θ y)) = delta 0 := by
      funext y
      have eq : regroup 2 θ y=0 ↔ y=0 := by
        rw [← regroup_zero 2 θ,Equiv.apply_eq_iff_eq]
      simp [delta,eq]
    have t := Binary.raw_cost (u:=v) (S i) a.hη θ _ hy j
    rw [re,control_dim] at t
    exact t
  have rem : Fits P a.u a.η (residual a.u a.H a.q a.m a.D a.c) R₀ := by
    intro i
    apply trial_bill (rectangles S) x u a.hη (by linarith [a.hmax]) i R₀ (exp_pos _)
    apply (design.residual_bound vU T (delta 0) j _ (cost i)
      (show CoverTest 0 c c from Or.inl ⟨rfl,le_rfl⟩)).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    change design.bill u c z ≤ exp (residual (x.place u) (weight (dim B) r m) q m
      (decay ρ c) (overhead m)/(x.place u).width)
    rw [Planar.residual,mul_div_cancel_left₀ _ (x.place u).positive.ne',← control_dim]
    exact hz.trans (by linarith [exp_pos (q*dim (Ctl B r m)-m*decay ρ c+overhead m)])
  exact Planar.exact P a.u a.v a.m a.ell a.t a.H a.r (log (Fintype.card L)) a.g a.q
    a.D a.c a.Δ a.η M R₀ a.size a.ht a.nt a.floor a.upper a.qpos a.src a.rem a.hη
    a.hmax a.small a.large src rem (exact_side hs vU.action T design.marks j)


def ExactCase (x u v : Corner) (r g : ℝ) :=
  ExactTest 2 x u v r g 1 (1/2) (swapSaving u (log 2))

include S in
theorem exact_shear (test : ExactCase x u v r g) (ok : δ≤g) :
    ExactRate n δ := by
  have e : Strict (x.place u) (x.place v) (dim B) v.x r g 1
      (decay (1/2) (swapSaving u (dim B))) := by
    simpa [dim,ZMod.card] using test.2.2
  apply Binary.exact_extend e (by simpa using ok)
  intro m k L _ w θ d
  exact Binary.exact_cost S e w test.1 test.2.1 (Design.byDiff B _ m)
    Binary.law (Design.differences_cap B _ m u) (fun _ => allowed _ _ m) θ d

end
end Binary
#print axioms Binary.exact_cost
#print axioms Binary.exact_shear
