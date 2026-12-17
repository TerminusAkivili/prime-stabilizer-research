import TernaryTask
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

def tilt : Circle := ⟨ξ,by change ξ∈Metric.sphere (0:ℂ) 1;simpa using (unit_test _).mp unitXi⟩

theorem dense_pos : DenseRange (fun n : ℕ => tilt^(n+1)) := by
  letI : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩
  let E := AddCircle.homeomorphCircle (T:=1) one_ne_zero
  obtain ⟨x,h⟩ := E.surjective tilt
  have t : x.toCircle=tilt := (AddCircle.homeomorphCircle_apply _ x).symm.trans h
  have a : addOrderOf x=0 := by
    by_contra n
    have j := congrArg AddCircle.toCircle (addOrderOf_nsmul_eq_zero x)
    rw [AddCircle.toCircle_nsmul,t,AddCircle.toCircle_zero] at j
    apply infinite_order _ (Nat.pos_of_ne_zero n)
    exact (Circle.coe_pow _ _).symm.trans (congrArg (fun z : Circle => (z:ℂ)) j)
  have b : DenseRange (fun k : ℤ => tilt^k) := by
    have y := E.surjective.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr a) E.continuous
    simpa only [Function.comp_def,E,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul,t]
      using y
  have c := (Homeomorph.mulRight tilt).surjective.denseRange.comp
    (denseRange_zpow_iff_pow.mp b) (Homeomorph.mulRight tilt).continuous
  simpa only [Function.comp_def,pow_succ] using c

theorem close_power (z : ℂ) (h : ‖z‖=1) {ε : ℝ} (p : 0<ε) :
    ∃ n : ℕ,‖z-ξ^(n+1)‖<ε := by
  let t : Circle := ⟨z,by change z∈Metric.sphere (0:ℂ) 1;simpa using h⟩
  obtain ⟨n,e⟩ := Metric.denseRange_iff.mp dense_pos t ε p
  refine ⟨n,?_⟩
  change dist z ((tilt^(n+1):Circle):ℂ)<ε at e
  rw [Circle.coe_pow,dist_eq_norm] at e
  exact e

end

end Ternary
#print axioms Ternary.dense_pos
#print axioms Ternary.close_power
