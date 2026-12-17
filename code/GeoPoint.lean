import GeoQuadrature
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

variable (u : Corner) {η : ℝ}

def A (u : Corner) (η : ℝ) : Point := (η*u.x,η*u.y)
def B (u : Corner) (η : ℝ) : Point := (-(η*u.x),η*u.y)

theorem neg_both (x y : Point) : dist2 (-x) (-y) = dist2 x y := by
  simp only [dist2,Prod.fst_neg,Prod.snd_neg]
  congr 1
  ring

theorem row (e : 0 < η) : dist2 (A u η) (B u η) = 2*η*u.x := by
  unfold dist2
  have hx := u.hx
  rw [← sqrt_sq (show 0 ≤ 2*η*u.x by positivity)]
  congr 1
  simp only [A,B]
  ring

theorem column (e : 0 < η) : dist2 (B u η) (-(A u η)) = 2*η*u.y := by
  unfold dist2
  have hy := u.hy
  rw [← sqrt_sq (show 0 ≤ 2*η*u.y by positivity)]
  congr 1
  simp only [A,B,Prod.fst_neg,Prod.snd_neg]
  ring

theorem oppositeA (e : 0 < η) : dist2 (A u η) (-(A u η)) = 2*η := by
  unfold dist2
  rw [← sqrt_sq (show 0 ≤ 2*η by positivity)]
  congr 1
  simp only [A,Prod.fst_neg,Prod.snd_neg]
  linear_combination 4*η^2*u.unit

theorem oppositeB (e : 0 < η) : dist2 (B u η) (-(B u η)) = 2*η := by
  unfold dist2
  rw [← sqrt_sq (show 0 ≤ 2*η by positivity)]
  congr 1
  simp only [B,Prod.fst_neg,Prod.snd_neg]
  linear_combination 4*η^2*u.unit

theorem centerA (e : 0 < η) : dist2 (A u η) 0 = η := by
  unfold dist2
  conv => rhs; rw [← sqrt_sq e.le]
  congr 1
  simp only [A,Prod.fst_zero,Prod.snd_zero]
  linear_combination η^2*u.unit

theorem centerB (e : 0 < η) : dist2 (B u η) 0 = η := by
  unfold dist2
  conv => rhs; rw [← sqrt_sq e.le]
  congr 1
  simp only [B,Prod.fst_zero,Prod.snd_zero]
  linear_combination η^2*u.unit

theorem symmetry (x y : Point) : dist2 x y = dist2 y x := by
  unfold dist2
  congr 1
  ring

theorem second_column (e : 0 < η) : dist2 (A u η) (-(B u η)) = 2*η*u.y := by
  rw [symmetry,← neg_both,neg_neg,column u e]

theorem moveA (x : Corner) (η : ℝ) :
    dist2 (A x 1) (A u η) = Corner.radius x u η := by simp [Corner.euclidean,A,dist2]

theorem moveB (x : Corner) (η : ℝ) :
    dist2 (B x 1) (B u η) = Corner.radius x u η := by
  simp only [B,Corner.euclidean,dist2,one_mul]
  congr 1
  ring

def formula (r : Cuts) :=
  (u.x+u.y-1)*(r.a+r.b+r.c+r.d) + (2-2*u.x)*r.h + (2-2*u.y)*r.v

theorem rectangle_price (e : 0 < η) (r : Cuts) :
    gaussian (price r (A u η) (B u η) (-(A u η)) (-(B u η))) = η * formula u r := by
  rw [(quadrature _ _ _).price,neg_both,row _ e,column _ e,
    symmetry (-(B u η)), second_column _ e,oppositeA _ e,oppositeB _ e,formula]
  ring

end
end Planar.Geometry
#print axioms Planar.Geometry.rectangle_price
