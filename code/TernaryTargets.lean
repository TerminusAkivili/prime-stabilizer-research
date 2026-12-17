import TernaryCorrections
import StrangeOrbits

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

open StrangeOrbits (Target)
def ref : T := ⟨1,1,-1⟩
def tilted (z : ℂ) : T := ⟨1,z,1⟩
def goal : Target → T
  | .R => ref
  | .T => tilted ξ
  | .U => tilted (conj ξ)

def goalP : Target → Three ℝ
  | .R => ⟨1/9,4/9,4/9⟩
  | .T => ⟨9/49,4/49,36/49⟩
  | .U => ⟨9/49,36/49,4/49⟩

theorem goal_unit (i : Target) : Flat (goal i) := by
  cases i <;> simp [goal,ref,tilted,StrangeCubic.Flat,StrangeCubic.U,unitXi,
    show conj ξ * ξ=1 by rw [mul_comm,unitXi]]

theorem spectrumR : tripleP (ket (goal .R))=goalP .R := by
  rw [tripleP_eq (goal_unit .R)]
  norm_num [goal,ref,goalP,StrangeCubic.spec,StrangeCubic.power,StrangeCubic.dif,
    Complex.normSq_apply,ω,Three.mk.injEq]

set_option maxHeartbeats 850000 in
theorem spectrumT : tripleP (ket (goal .T))=goalP .T := by
  rw [tripleP_eq (goal_unit .T)]
  norm_num [goal,tilted,goalP,StrangeCubic.spec,StrangeCubic.power,StrangeCubic.dif,
    Complex.normSq_apply,ξ,ω,Three.mk.injEq,Complex.div_re,Complex.div_im]
  all_goals ring_nf
  have q : Real.sqrt 3^4=9 := by rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (by norm_num)];norm_num
  norm_num [q,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem goal_spectrum (i : Target) : tripleP (ket (goal i))=goalP i := by
  cases i
  · exact spectrumR
  · exact spectrumT
  have e : goal .U=StrangeClassify.flip (goal .T) := by simp [goal,tilted,StrangeClassify.flip]
  rw [e,tripleP_eq (StrangeClassify.flat_flip (goal_unit .T)),StrangeClassify.flip_spec]
  have x := spectrumT
  rw [tripleP_eq (goal_unit .T)] at x
  exact congrArg (fun t => StrangeClassify.reflect t) x

end

end Ternary
#print axioms Ternary.goal_spectrum
