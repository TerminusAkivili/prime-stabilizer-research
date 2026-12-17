import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open ProbabilityTheory

theorem half_moment :
    (∫ x : ℝ in Set.Ioi 0, x * exp (-(x^2)/2)) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h := integral_mul_cexp_neg_mul_sq (b:=(1:ℂ)/2) (by norm_num)
  convert h using 1
  · congr 1
    ext x
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,
      Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring_nf
  · norm_num

def factor := √(2*π)/2

theorem abs_gaussian_one :
    factor * (∫ x, |x| ∂gaussianReal 0 1) = 1 := by
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x : ℝ => (√(2*π))⁻¹ * (|x| * exp (-(|x|^2)/2)) := by
    funext x
    simp [gaussianPDFReal_def,smul_eq_mul,sq_abs]
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num),he,integral_const_mul,
    integral_comp_abs (f:=fun x => x * exp (-(x^2)/2)),half_moment]
  unfold factor
  have hp : √(2*π) ≠ 0 := by positivity
  field_simp

end
end Planar.Geometry
#print axioms Planar.Geometry.abs_gaussian_one
