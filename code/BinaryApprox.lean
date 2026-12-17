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
open Amplification Real Filter
variable {x u v : Corner} {r g δ : ℝ} {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
variable {q ρ l d a c D gain : ℝ}

def Estimate2 (n : ℕ) (δ : ℝ) :=
  Estimate (dict (Samples 2 n)) (FlatAnchor.target χ poly) (exp (n*δ))⁻¹

theorem conditional_fidelity
    (price : ℝ) (hp : 0 < price) (step : ℕ) (hs : 0 < step)
    (build : ∀ k : ℕ, 0 < k →
      Planar.Scheme (packet n (step*k)) (fun _ => 0) (price^(step*k))) :
    Estimate (dict (Samples 2 n)) (target χ poly) (price⁻¹) :=
  FlatAnchor.estimate (D:=Fin n × Fin 3) (F:=B) χ (ZMod.isPrimitive_stdAddChar 2)
    (poly (p:=2) (n:=n)) (dict (Samples 2 n)) translation scales price hp step hs
    (packet n) rescaled closed build

set_option maxHeartbeats 1600000 in
def assemble (corr : WireCorrelation (rectangles S))
    (test : Criteria x u v (dim B) r g q ρ l d a a c D)
    (stage : test.Ready (Fintype.card Unit) (Fintype.card (Planar.Label 2)) m)
    (hb : (b:ℝ) = m*a)
    (design : Design B (Controls B (control (dim B) r m)) (Controls B (control (dim B) r m))
      (control (dim B) r m) m shearMap)
    (law : design.Law ρ) (cap : design.Capacity u q)
    (cost : ∀ i, design.allowed u ((S i).chart u (comparison test stage).η) c)
    (θ : Slots Unit m b ≃ Fin k × Fin n)
    [Nonempty (Slots Unit m b)] (price : gain ≤ exp ((m:ℝ)*g)) :
    Scheme (packet n k) (fun _ => 0) gain where
  index := Cell (Ctl B r m) (Data B m)
  systems := Ω
  target := wire (Ctl B r m) (Data B m)
  nonzero := by rw [wire_mass]; positivity
  w := wireLog B (Ctl B r m) m
  W := x.wid
  P := fromAtlas (rectangles S) x (Ctl B r m) B m
  correlation := fromAtlas_corr (rectangles S) x corr
  a := comparison test stage
  saving := price
  encode := by
    intro L _ y hy dy ry
    have e := rebase (regroup 2 θ) 0 y
    rw [regroup_zero] at e
    refine trials test design (rectangles S) stage hb (simple_valid 2) (shear_balance a) law cap cost (torus 2 _)
      (fun z => y (regroup 2 θ z)) (by dsimp only; rw [regroup_zero]; exact hy)
      (e.trans_le dy) _ ?_
    intro j i
    rw [← control_dim]
    exact Binary.raw_cost (S i) (comparison test stage).hη θ y ry j

theorem extend
    (hn : 0 < n)
    (test : Criteria x u v (dim B) r g q ρ l d a a c D) (rate : IntegralRate a)
    (ok : (Fintype.card Unit+a)*δ ≤ g)
    (build : ∀ {m b k : ℕ}, test.Ready (Fintype.card Unit) (Fintype.card (Planar.Label 2)) m →
      (b:ℝ) = m*a → (Slots Unit m b ≃ Fin k × Fin n) → Nonempty (Slots Unit m b) →
      exp (n*δ)^k ≤ exp (m*g) → Nonempty (Scheme (packet n k) (fun _ => 0) (exp (n*δ)^k))) :
    Estimate2 n δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (test.eventual (Fintype.card Unit) (Fintype.card (Planar.Label 2)))
  obtain ⟨step,hs,hl⟩ := length_choice Unit hn rate N
  apply conditional_fidelity _ (exp_pos _) step hs
  intro j hj
  apply Classical.choice
  obtain ⟨m,b,hm,hb,he⟩ := hl j hj
  have θ : Slots Unit m b ≃ Fin (step*j) × Fin n :=
    Fintype.equivOfCardEq (by rw [slot_count,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he])
  haveI : NeZero (step*j) := ⟨(Nat.mul_pos hs hj).ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  exact (build (hN m hm) hb θ (Nonempty.map θ.symm inferInstance) (gain_bound he hb ok))

def ShearCase (x u v : Corner) (r g l d a D : ℝ) :=
  Criteria x u v (log 2) r g 1 (1/2) l d a a (swapSaving u (log 2)) D

theorem shear_estimate (corr : WireCorrelation (rectangles S)) (hn : 0<n)
    (test : ShearCase x u v r g l d a D) (rate : IntegralRate a) (ok : (1+a)*δ≤g) :
    Estimate2 n δ := by
  have crit : Criteria x u v (dim B) r g 1 (1/2) l d a a
      (swapSaving u (dim B)) D := by simpa [ShearCase,dim,ZMod.card] using test
  apply Binary.extend hn crit rate (by simpa using ok)
  intro m b k stage hb θ inst price
  letI := inst
  exact ⟨Binary.assemble S corr crit stage hb (Design.byDiff B _ m) Binary.law
    (Design.differences_cap B _ m u) (fun _ => allowed _ _ m) θ price⟩

end
end Binary
#print axioms Binary.conditional_fidelity
#print axioms Binary.assemble
#print axioms Binary.extend
#print axioms Binary.shear_estimate
