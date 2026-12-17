import TernarySector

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

open StrangePhase
open StrangePlan (E)

theorem wave_in_ring (k : Fin r → V n) (s : W r) (v : V n) :
    ∃ a : E, wave k s v=embed a := by
  unfold wave
  generalize (univ : Finset (W r))=D
  induction D using Finset.induction_on with
  | empty => exact ⟨(0,0),by simp [embed]⟩
  | insert x D h ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨StrangePlan.plus
      (StrangePlan.phase (dot x s).val (mark (v+lin k x),0)) a,?_⟩
    rw [sum_insert h,e,embed_add,embed_phase]
    simp [ch,embed]

theorem spec_cast (k : Fin r → V n) (s : W r) (v : V n) :
    (spec k s v : ℝ)=Complex.normSq (wave k s v) := by
  obtain ⟨a,e⟩ := wave_in_ring k s v
  rw [spec,power,e,← embed_sq,Int.floor_intCast]

theorem massIndex_cast (k : Fin r → V n) (s : W r) :
    (massIndex k s : ℂ)=wave k s 0 := by
  have g := wave_neg k s 0
  rw [neg_zero] at g
  obtain ⟨⟨a,b⟩,e⟩ := wave_in_ring k s 0
  rw [e] at g
  have h := congrArg Complex.im g
  have hb : (b:ℝ)=0 := by
    simp [embed,ω] at h
    have y : (b:ℝ)*(Real.sqrt 3/2)=0 := by linarith
    exact (mul_eq_zero.mp y).resolve_right (by positivity)
  have z : b=0 := by exact_mod_cast hb
  simp [massIndex,e,z,embed]

end

end Ternary
#print axioms Ternary.massIndex_cast
#print axioms Ternary.spec_cast
