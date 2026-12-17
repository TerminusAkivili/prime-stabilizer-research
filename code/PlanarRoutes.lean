import PlanarLength
open Finset Real RankTransfer CubicBound
open scoped Classical
namespace Planar
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
    {x u v : Corner} {r g δ l d a D : ℝ}
local notation "F" => ZMod p

def ShearTest (p : ℕ) (x u v : Corner) (r g l d a D : ℝ) :=
  Criteria x u v (log p) r g 1 (2/p) l d a a (shearSaving u (log p)) D

def ResidueTest (p : ℕ) (x u v : Corner) (r g l d a D : ℝ) :=
  Criteria x u v (log p) r g (Design.multiple u) (coin p) l d (ResidueProgram.tilt a)
    (5*a) (swapSaving u (log p)) D

theorem char_ne_two (odd : (2:F)≠0) : ringChar F≠2 := by
  intro h
  have e : (ringChar F : F) = 0 := ringChar.Nat.cast_ringChar
  rw [h,Nat.cast_ofNat] at e
  exact odd e

set_option maxHeartbeats 1000000 in
theorem shear_estimate (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F) ≠ 0) (hn : 0 < n) (test : ShearTest p x u v r g l d a D)
    (rate : IntegralRate a) (ok : (1+a)*δ ≤ g) : CubicEstimate p n δ := by
  have crit : Criteria x u v (dim F) r g 1 (2/(Fintype.card F:ℝ)) l d a a
      (shearSaving u (dim F)) D := by simpa [ShearTest,ZMod.card] using test
  apply extend Unit odd hn crit rate (by simpa using ok)
  intro m b k stage hb θ inst price
  letI := inst
  exact ⟨assemble S corr odd crit stage hb (simple_valid p) (shear_balance a)
    (shearPaths p) (Design.byDiff F _ m) (Design.differences_law odd)
    (Design.differences_cap F _ m u) (fun i => byDiff_cost _ _ m
      (graph i u _ (comparison crit stage).hη)) θ price⟩

set_option maxHeartbeats 1700000 in
theorem residue_estimate (corr : WireCorrelation (rectangles S))
    (odd : (2:F) ≠ 0) (hn : 0 < n) (test : ResidueTest p x u v r g l d a D)
    (rate : IntegralRate (5*a)) (ha : 1/35 ≤ a) (ok : (5+5*a)*δ ≤ g) :
    CubicEstimate p n δ := by
  have crit : Criteria x u v (dim F) r g (Design.multiple u) (coin (Fintype.card F))
      l d (ResidueProgram.tilt a) (5*a) (swapSaving u (dim F)) D := by
    simpa [ResidueTest,ZMod.card] using test
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (char_ne_two odd)
  apply extend (Fin 5) odd hn crit rate (by simpa using ok)
  intro m b k stage hb θ inst price
  letI := inst
  exact ⟨assemble S corr odd crit stage hb (Switch.valid odd (char_ne_two odd) hz)
    (residue_balance ha) (Switch.fivePaths z) (Design.byOrder z _ m)
    (Design.ordered_law odd (char_ne_two odd) hz)
    (Design.ordered_cap z _ m u) (fun _ => byOrder_cost _ z _ m) θ price⟩

end
end Planar
#print axioms Planar.shear_estimate
#print axioms Planar.residue_estimate
