import PlanarCut
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

/-- The seven unoriented, proper bipartitions of four sites. The last
one is retained, even though a straight line cannot make that cut. -/
structure Cuts where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  h : ℝ
  v : ℝ
  cross : ℝ

def Cuts.atSet (r : Cuts) : Bool → Bool → Bool → Bool → ℝ
  | true,false,false,false | false,true,true,true => r.a
  | false,true,false,false | true,false,true,true => r.b
  | false,false,true,false | true,true,false,true => r.c
  | false,false,false,true | true,true,true,false => r.d
  | true,true,false,false | false,false,true,true => r.h
  | true,false,false,true | false,true,true,false => r.v
  | true,false,true,false | false,true,false,true => r.cross
  | _,_,_,_ => 0

def apart (x y : Bool) : ℝ := if x=y then 0 else 1

/-- On all line cuts of a parallelogram a general cut valuation is a
linear combination of the six pair-separation tests, pointwise. -/
theorem split_cut (r : Cuts) (a b c d : Bool)
    (h : ¬(a=c ∧ b=d ∧ a≠b)) :
    r.atSet a b c d =
      ((r.a+r.b-r.h)/2)*apart a b +
      ((r.b+r.c-r.v)/2)*apart b c +
      ((r.c+r.d-r.h)/2)*apart c d +
      ((r.d+r.a-r.v)/2)*apart d a +
      ((r.h+r.v-r.b-r.d)/2)*apart a c +
      ((r.h+r.v-r.a-r.c)/2)*apart b d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [apart,Cuts.atSet] at h ⊢ <;> ring

def above (x t : ℝ) : Bool := decide (t < x)

theorem not_cross {a b c d : ℝ} (e : a+c=b+d) (t : ℝ) :
    ¬(above a t=above c t ∧ above b t=above d t ∧ above a t≠above b t) := by
  simp only [above,decide_eq_decide]
  intro ⟨ha,hb,hab⟩
  apply hab
  simp only [decide_eq_decide]
  constructor
  · intro h
    have := ha.mp h
    by_contra hn
    have := mt hb.mpr hn
    linarith
  · intro h
    have := hb.mp h
    by_contra hn
    have := mt ha.mpr hn
    linarith

def betweenTest (a b : ℝ) (t : ℝ) := apart (above a t) (above b t)

theorem test_interval {a b : ℝ} (h : a ≤ b) :
    betweenTest a b = (Set.Ico a b).indicator (fun _ => 1) := by
  funext t
  simp only [betweenTest,above,apart,Set.indicator,Set.mem_Ico,decide_eq_decide]
  split_ifs <;> first | rfl | (exfalso; grind)

theorem test_symm (a b : ℝ) : betweenTest a b = betweenTest b a := by
  funext t
  simp only [betweenTest,apart,eq_comm]

theorem test_integrable (a b : ℝ) : Integrable (betweenTest a b) := by
  wlog h : a ≤ b
  · rw [test_symm]; exact this b a (le_of_not_ge h)
  rw [test_interval h,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem test_integral (a b : ℝ) : (∫ t, betweenTest a b t) = |a-b| := by
  wlog h : a ≤ b
  · rw [test_symm,abs_sub_comm]; exact this b a (le_of_not_ge h)
  rw [test_interval h,integral_indicator measurableSet_Ico,setIntegral_const,
    volume_real_Ico,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one,
    abs_of_nonpos (sub_nonpos.mpr h),neg_sub]

end
end Planar.Geometry
#print axioms Planar.Geometry.split_cut
#print axioms Planar.Geometry.test_integral
