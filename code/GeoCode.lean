import GeoRectangle
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

variable {L X Y Z U : Type} [Fintype L]

def projected (a : L → X) (b : L → Y) (c : L → Z) (d : L → U) : Cuts where
  a := cutLog a (fun i => (b i,c i,d i))
  b := cutLog b (fun i => (a i,c i,d i))
  c := cutLog c (fun i => (a i,b i,d i))
  d := cutLog d (fun i => (a i,b i,c i))
  h := cutLog (fun i => (a i,b i)) (fun i => (c i,d i))
  v := cutLog (fun i => (a i,d i)) (fun i => (b i,c i))
  cross := cutLog (fun i => (a i,c i)) (fun i => (b i,d i))

theorem projected_price (u : Corner) {η : ℝ} (he : 0 < η)
    (a : L → X) (b : L → Y) (c : L → Z) (d : L → U) :
    gaussian (price (projected a b c d) (A u η) (B u η) (-(A u η)) (-(B u η))) =
      η * integral4 u a b c d := rectangle_price _ he _

def indicator4 (a : L → X) (b : L → Y) (c : L → Z) (d : L → U) (x : X × Y × Z × U) : ℂ :=
  if ∃ i, (a i,b i,c i,d i) = x then 1 else 0

/-- Theorem A.1 on the plane, restricted to four sites but with arbitrary
positions and arbitrary additive codes. Source coordinates are injective
jointly, hence |L| is the size of the code. Natural logarithms. -/
def GaussianLaw (S : Ordinary) : Prop :=
  ∀ {L X Y Z U : Type} [Fintype L] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    [AddCommGroup L] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup U]
    (a : L →+ X) (b : L →+ Y) (c : L →+ Z) (d : L →+ U),
    Function.Injective (fun i => (a i,b i,c i,d i)) →
    ∀ p q r s : Point, S.val (quad p q r s) (indicator4 a b c d) =
      exp (gaussian (price (projected a b c d) p q r s))

theorem graph_indicator {F : Type} [Fintype F] (z : Equiv.Perm (Pair F)) :
    flatten (site (permK z)) = indicator4 (fun i => (z i).1) (fun i => (z i).2)
      Prod.fst Prod.snd := by
  funext ⟨a,b,c,d⟩
  simp [indicator4,flatten,site,permK,Prod.ext_iff,eq_comm]

theorem graph_rule {S : Ordinary} (h : GaussianLaw S) (u : Corner) {η : ℝ} (he : 0 < η)
    (F : Type) [Field F] [Fintype F] : GraphRule (S.atlas.chart u η) F := by
  intro z hz
  let a : Pair F →+ F := AddMonoidHom.mk' (fun i => (z i).1)
    (fun i j => congrArg Prod.fst (hz i j))
  let b : Pair F →+ F := AddMonoidHom.mk' (fun i => (z i).2)
    (fun i j => congrArg Prod.snd (hz i j))
  let c : Pair F →+ F := AddMonoidHom.fst F F
  let d : Pair F →+ F := AddMonoidHom.snd F F
  have inj : Function.Injective (fun i => (a i,b i,c i,d i)) := by
    intro i j e
    exact congrArg (fun t : F × F × F × F => t.2.2) e
  rw [S.atlas_val u he,graph_indicator]
  change (S.val (quad (A u η) (B u η) (-(A u η)) (-(B u η))) (indicator4 a b c d)) ^ (1/(η*u.wid)) = _
  rw [h a b c d inj,projected_price u he,scaleExp he u.width_pos]
  rfl

end
end Planar.Geometry
#print axioms Planar.Geometry.projected_price
#print axioms Planar.Geometry.graph_rule
