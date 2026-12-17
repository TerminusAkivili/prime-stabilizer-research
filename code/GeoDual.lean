import GeoNormal
import Mathlib.Probability.Distributions.Gaussian.Multivariate
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open ProbabilityTheory

abbrev Point := ℝ × ℝ
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
def dist2 (x y : Point) := √((x.1-y.1)^2 + (x.2-y.2)^2)
def vec (x : Point) : Plane2 := WithLp.toLp 2 ![x.1,x.2]
def dot (x : Point) : StrongDual ℝ Plane2 :=
  InnerProductSpace.toDual ℝ Plane2 (vec x)

theorem norm_dot (x y : Point) : ‖dot x-dot y‖ = dist2 x y := by
  rw [dot,dot,← map_sub,LinearIsometryEquiv.norm_map,EuclideanSpace.norm_eq]
  simp [dist2,Fin.sum_univ_two,vec,Real.norm_eq_abs,sq_abs]

theorem dot_neg (x : Point) : dot (-x) = -dot x := by
  have e : vec (-x) = - vec x := by
    ext i
    fin_cases i <;> simp [vec]
  rw [dot,dot,e,map_neg]

theorem abs_moment (L : StrongDual ℝ Plane2) :
    factor * (∫ g, |L g| ∂stdGaussian Plane2) = ‖L‖ := by
  have e : (stdGaussian Plane2).map L = (gaussianReal 0 1).map (‖L‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext (coe_toNNReal _ (sq_nonneg _))
  rw [← integral_map (φ:=L) (f:=fun x : ℝ => |x|) L.continuous.aemeasurable
    (by fun_prop),e, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul,abs_norm,integral_const_mul]
  rw [mul_left_comm,abs_gaussian_one,mul_one]

theorem projection (x y : Point) :
    factor * (∫ g, |dot x g-dot y g| ∂stdGaussian Plane2) = dist2 x y :=
  (abs_moment (dot x-dot y)).trans (norm_dot _ _)

end
end Planar.Geometry
#print axioms Planar.Geometry.projection
