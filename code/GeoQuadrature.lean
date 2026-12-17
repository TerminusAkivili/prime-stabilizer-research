import GeoDual
import GeoCut
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open ProbabilityTheory
abbrev Test := Plane2 → ℝ → ℝ

def gaussian (f : Test) := factor * (∫ g, ∫ t, f g t ∂volume ∂stdGaussian Plane2)

structure Evaluates (f : Test) (a : ℝ) : Prop where
  inner : ∀ g, Integrable (f g)
  outer : Integrable (fun g => ∫ t, f g t) (stdGaussian Plane2)
  price : gaussian f = a

theorem Evaluates.add {f g : Test} {a b : ℝ} (hf : Evaluates f a) (hg : Evaluates g b) :
    Evaluates (fun x t => f x t + g x t) (a+b) := by
  have e : (fun x => ∫ t, f x t + g x t) =
      fun x => (∫ t, f x t) + ∫ t, g x t :=
    funext fun x => integral_add (hf.inner x) (hg.inner x)
  constructor
  · exact fun x => (hf.inner x).add (hg.inner x)
  · rw [e]; exact hf.outer.add hg.outer
  · rw [← hf.price,← hg.price,gaussian,gaussian,gaussian,e,
      integral_add hf.outer hg.outer,mul_add]

theorem Evaluates.mul {f : Test} {a : ℝ} (hf : Evaluates f a) (r : ℝ) :
    Evaluates (fun x t => r * f x t) (r*a) := by
  constructor
  · exact fun x => (hf.inner x).const_mul _
  · simp only [integral_const_mul]
    exact hf.outer.const_mul _
  · rw [← hf.price]
    simp only [gaussian,integral_const_mul]
    ring

def pairTest (x y : Point) : Test := fun g => betweenTest (dot x g) (dot y g)

theorem pair_price (x y : Point) : Evaluates (pairTest x y) (dist2 x y) := by
  constructor
  · exact fun g => test_integrable _ _
  · simp only [pairTest,test_integral]
    exact (IsGaussian.integrable_dual (stdGaussian Plane2) (dot x-dot y)).abs
  · simp only [gaussian,pairTest,test_integral]
    exact projection x y

def price (r : Cuts) (a b c d : Point) : Test := fun g t =>
  r.atSet (above (dot a g) t) (above (dot b g) t) (above (dot c g) t) (above (dot d g) t)

theorem quadrature (r : Cuts) (a b : Point) :
    Evaluates (price r a b (-a) (-b))
      (((r.a+r.b-r.h)/2)*dist2 a b +
      ((r.b+r.c-r.v)/2)*dist2 b (-a) +
      ((r.c+r.d-r.h)/2)*dist2 (-a) (-b) +
      ((r.d+r.a-r.v)/2)*dist2 (-b) a +
      ((r.h+r.v-r.b-r.d)/2)*dist2 a (-a) +
      ((r.h+r.v-r.a-r.c)/2)*dist2 b (-b)) := by
  have e : price r a b (-a) (-b) = fun g t =>
      ((r.a+r.b-r.h)/2)*pairTest a b g t +
      ((r.b+r.c-r.v)/2)*pairTest b (-a) g t +
      ((r.c+r.d-r.h)/2)*pairTest (-a) (-b) g t +
      ((r.d+r.a-r.v)/2)*pairTest (-b) a g t +
      ((r.h+r.v-r.b-r.d)/2)*pairTest a (-a) g t +
      ((r.h+r.v-r.a-r.c)/2)*pairTest b (-b) g t := by
    funext g t
    exact split_cut _ _ _ _ _ (not_cross (by simp [dot_neg]) _)
  rw [e]
  repeat' first | apply Evaluates.add | apply Evaluates.mul | apply pair_price

end
end Planar.Geometry
#print axioms Planar.Geometry.quadrature
