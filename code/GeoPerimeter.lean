import GeoWidth
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

theorem width_pair (a b : Point) : width {a,b} = dist2 a b := by
  have e : separates {a,b} = pairTest a b := by
    funext g t
    simp only [separates,exists_mem_insert,mem_singleton,exists_eq_left,pairTest,betweenTest]
    cases above (dot a g) t <;> cases above (dot b g) t <;> simp [apart]
  rw [width_eq _ (by simp),e,(pair_price _ _).price]

theorem width_triangle (a b c : Point) :
    width {a,b,c} = (dist2 a b + dist2 b c + dist2 c a)/2 := by
  have e : separates {a,b,c} = fun g t =>
      (1/2)*(pairTest a b g t + pairTest b c g t + pairTest c a g t) := by
    funext g t
    simp only [separates,exists_mem_insert,mem_singleton,exists_eq_left,pairTest,betweenTest]
    cases above (dot a g) t <;> cases above (dot b g) t <;> cases above (dot c g) t <;>
      norm_num [apart]
  rw [width_eq _ (by simp),e,(((pair_price a b).add (pair_price b c)).add
    (pair_price c a) |>.mul (1/2)).price]
  ring

def square (a b : Point) : Finset Point := {a,b,-a,-b}

theorem width_rectangle (u : Corner) {η : ℝ} (he : 0 < η) :
    width (square (A u η) (B u η)) = η*u.wid := by
  let r : Cuts := ⟨1,1,1,1,1,1,1⟩
  have e (a b : Point) : separates (square a b) = price r a b (-a) (-b) := by
    funext g t
    simp only [square,separates,exists_mem_insert,mem_singleton,exists_eq_left,price]
    cases above (dot a g) t <;> cases above (dot b g) t <;>
      cases above (dot (-a) g) t <;> cases above (dot (-b) g) t <;>
      simp [Cuts.atSet,r]
  rw [width_eq _ (by simp [square]),e,rectangle_price _ he]
  simp only [formula,r,Corner.wid]
  ring

def frame (u : Corner) (η : ℝ) (a b : Point) :=
  dist2 a b = 2*η*u.x ∧ dist2 a 0 = η ∧ dist2 b 0 = η

theorem north (u : Corner) {η : ℝ} (he : 0 < η) : frame u η (A u η) (B u η) :=
  ⟨row _ he,centerA _ he,centerB _ he⟩

theorem south (u : Corner) {η : ℝ} (he : 0 < η) : frame u η (-A u η) (-B u η) := by
  have hm (a : Point) : dist2 (-a) 0 = dist2 a 0 := by simpa using neg_both a 0
  rw [frame,neg_both,hm,hm]
  exact north u he

theorem frame.width {u : Corner} {η : ℝ} {a b : Point} (h : frame u η a b) :
    Geometry.width {a,b,0} = η*(1+u.x) := by
  rw [width_triangle,h.1,h.2.2,symmetry 0,h.2.1]
  ring

end
end Planar.Geometry
#print axioms Planar.Geometry.width_pair
#print axioms Planar.Geometry.width_triangle
#print axioms Planar.Geometry.width_rectangle
