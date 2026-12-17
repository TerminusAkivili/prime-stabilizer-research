import GeoRectangle
import GeoTriangle
import GeoGlue
import GeoGaussian
import PlanarComplete
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

namespace Ordinary
variable (S : Ordinary)

def spectrum : Spectrum where
  toAtlas := S.atlas
  top u η := S.triangle u (size η) (size_pos η) _ _ (north u (size_pos η))
  bottom u η := S.triangle u (size η) (size_pos η) _ _ (south u (size_pos η))
  contract f g u η r s e h k := by
    simp only [triangle,size_eq e] at h k
    rw [S.atlas_val u e,scaleLe e u.width_pos (S.nonneg _ _)]
    rw [scaleLe e (add_pos zero_lt_one u.hx) (S.nonneg _ _)] at h k
    rw [mul_add,exp_add]
    exact (S.glue _ _ _ _ f g).trans (mul_le_mul h k (S.nonneg _ _) (exp_pos _).le)

end Ordinary

def systems {Ω : Type} (S : Ω → Ordinary) (i : Ω) : Spectrum := (S i).spectrum

theorem codes {Ω : Type} {S : Ω → Ordinary} (h : ∀ i, CodeFormula (S i))
    (p : ℕ) [Fact p.Prime] : Graphs (systems S) p := by
  intro i u η e
  exact graph_rule (S:=S i) (CodeFormula.gaussian (h i)) u e (ZMod p)

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.spectrum
#print axioms Planar.Geometry.codes
