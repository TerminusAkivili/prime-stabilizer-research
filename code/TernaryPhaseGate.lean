import TernaryTripleSpec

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

def phaseFn (i : Q) := ch (dot i i)

theorem phaseUnit (i : Q) : ‖phaseFn i‖=1 := (unit_test _).mp (ch_unit _)
theorem phase_law (u x : Q) :
    frequency 1 u x * phaseFn (x+u)=phaseFn u*phaseFn x := by
  change ch (dot u x)*ch (dot (x+u) (x+u))=ch (dot u u)*ch (dot x x)
  rw [← ch_add,← ch_add,dot_add,dot_add',dot_add',dot_flip x u]
  congr 1
  linear_combination triple_zero (dot u x)

def quadratic : Clifford Q Q where
  map := unitaryEquiv (diag phaseFn) (diag_gram phaseUnit) rfl
  lab := shear (frequency 1)
  gram := diag_gram phaseUnit
  act v := by
    refine ⟨phaseFn v.1,ch_ne _,fun f => ?_⟩
    funext x
    change (v.2+frequency 1 v.1) x * (phaseFn (x+v.1)*f (x+v.1)) =
      phaseFn v.1*(phaseFn x*(v.2 x*f (x+v.1)))
    rw [AddChar.add_apply]
    linear_combination v.2 x*f (x+v.1)*phase_law v.1 x

theorem quad_orbit (u : T) : Orbit (ket u) (ket (StrangeClassify.quadGate u)) := by
  have e : quadratic.map (ket u)=ket (StrangeClassify.quadGate u) := by
    change diag phaseFn (ket u)=_
    apply ket_ext <;> simp only [AbelPauli.diag,LinearMap.coe_mk,AddHom.coe_mk,ket0,ket1,ket2,
      phaseFn,dot_one,zero_mul,one_mul,show (2:F)*2=1 by decide,ch_0,ch_1,
      StrangeClassify.quadGate]
  rw [← e]
  exact Orbit.gate _ _

theorem clock_orbit (u : T) (c : ℂ) (nc : c≠0) (j : ℕ) :
    Orbit (ket u) (ket (StrangeLift.withClock u c j)) := by
  let v := lab 1 (dir 0 (↑j))
  have e (x : F) : shift v (ket u) (wire x) = ch (↑j*x)*ket u (wire x) := by
    change ch (dot (wire (↑j)) (wire x))*ket u (wire x+ -wire 0)=_
    rw [dot_one,map_zero,neg_zero,add_zero]
  refine ⟨.pulse v,c,nc,?_⟩
  change _ = c • shift v (ket u)
  apply ket_ext <;> simp only [Pi.smul_apply,smul_eq_mul,e,mul_zero,mul_one,mul_two,
    ch_add,ch_0,ch_nat,ket0,ket1,ket2,StrangeLift.withClock] <;> ring

end

end Ternary
#print axioms Ternary.quad_orbit
#print axioms Ternary.clock_orbit
