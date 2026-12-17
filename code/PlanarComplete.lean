import PlanarPair
open Finset Real RankTransfer Amplification CubicBound Filter
open scoped Classical
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n k m b : ℕ}
local notation "F" => ZMod p

theorem rebase {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (o : I) (y : J → ℂ) :
    distanceSq (fun i => y (e i)) (delta o) = distanceSq y (delta (e o)) := by
  unfold distanceSq mass
  apply Fintype.sum_equiv e
  intro i
  simp [delta]

variable {x u v : Corner} {r g q ρ l d A B c D gain : ℝ}
    {K Z H I R Ω : Type} [Fintype K] [DecidableEq K]
    [AddCommGroup H] [Module (ZMod p) H] [Fintype H]
    [Fintype R] [Nonempty R] [Fintype Z] [Nonempty Z] [Nonempty Ω]
    {s : Schedule K (Label p)} {U : Gate K (Label p) (ZMod p) Z}
    {perm : ZMod p → Equiv.Perm (Pair (ZMod p))}
    (S : Ω → Spectrum)

def rectangles (S : Ω → Spectrum) (i : Ω) := (S i).toAtlas

/-- The item 2 hypothesis only on graphs. It is not invoked by the
residue construction. -/
def Graphs (S : Ω → Spectrum) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ i u η, 0 < η → GraphRule ((S i).chart u η) (ZMod p)

set_option maxHeartbeats 1600000 in
def assemble (corr : WireCorrelation (rectangles S)) (odd : (2:F) ≠ 0)
    (test : Criteria x u v (dim F) r g q ρ l d A B c D)
    (stage : test.Ready (Fintype.card K) (Fintype.card (Label p)) m)
    (hb : (b:ℝ) = m*B) (vU : Valid s U perm) (hs : s.Balanced B A)
    (G : Paths p K Z H s U)
    (design : Design F I R (control (dim F) r m) m perm)
    (law : design.Law ρ) (cap : design.Capacity u q)
    (cost : ∀ i, design.allowed u ((S i).chart u (comparison test stage).η) c)
    (θ : Slots K m b ≃ Fin k × Fin n)
    [Nonempty (Slots K m b)] (price : gain ≤ exp ((m:ℝ)*g)) :
    Scheme (block p n k) (fun _ => 0) gain where
  index := Cell (Ctl F r m) (Data F m)
  systems := Ω
  target := wire (Ctl F r m) (Data F m)
  nonzero := by rw [wire_mass]; positivity
  w := wireLog F (Ctl F r m) m
  W := x.wid
  P := fromAtlas (rectangles S) x (Ctl F r m) F m
  correlation := fromAtlas_corr (rectangles S) x corr
  a := comparison test stage
  saving := price
  encode := by
    intro L _ y hy dy ry
    have e := rebase (regroup p θ) 0 y
    rw [regroup_zero] at e
    refine trials test design (rectangles S) stage hb vU hs law cap cost (torus p _)
      (fun z => y (regroup p θ z)) (by dsimp only; rw [regroup_zero]; exact hy)
      (e.trans_le dy) _ ?_
    intro j i
    rw [← control_dim]
    exact raw_cost G odd (S i) (comparison test stage).hη θ y ry j

theorem slot_count (K : Type) [Fintype K] (m b : ℕ) :
    Fintype.card (Slots K m b) = m*Fintype.card K+b := by
  simp [Slots]

def testSize (s _t z n : ℕ) := n*s*z
def actual (_s t z n : ℕ) := n*t*z
def billed (K : Type) [Fintype K] (s t : ℕ) := t*Fintype.card K+s

def groupSlots (K : Type) [Fintype K] (s t z n : ℕ) :
    Slots K (actual s t z n) (testSize s t z n) ≃ Fin (billed K s t*z) × Fin n :=
  Fintype.equivOfCardEq (by
    rw [slot_count,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold actual testSize billed
    ring)

end
end Planar
#print axioms Planar.assemble
