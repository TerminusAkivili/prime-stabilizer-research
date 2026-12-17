import TernaryCorrections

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

def clockPhases (y : Q → ℂ) :=
  ∃ r s : F,y (wire 1)=ch r*y (wire 0) ∧ y (wire 2)=ch s*y (wire 0)

theorem shift_test (y : Q → ℂ) (t : F) (c : ℂ) :
    shift (lab 1 (dir 1 t)) y=c • y ↔
    y (wire 2)=c*y (wire 0) ∧ ch t*y (wire 0)=c*y (wire 1) ∧
      ch (t*2)*y (wire 1)=c*y (wire 2) := by
  have s (j : F) : shift (lab 1 (dir 1 t)) y (wire j)=ch (t*j)*y (wire (j+ -1)) := by
    change ch (dot (wire t) (wire j))*y (wire j+ -wire 1)=_
    rw [dot_one,map_add,map_neg]
  have test (a b : Q → ℂ) : a=b ↔ a (wire 0)=b (wire 0) ∧ a (wire 1)=b (wire 1) ∧
      a (wire 2)=b (wire 2) :=
    ⟨by rintro rfl;exact ⟨rfl,rfl,rfl⟩,fun h => ket_ext h.1 h.2.1 h.2.2⟩
  rw [test]
  simp only [s,zero_add,show (-1:F)=2 by decide,show (1:F)+2=0 by decide,
    show (2:F)+2=1 by decide,mul_zero,mul_one,ch_0,one_mul,Pi.smul_apply,smul_eq_mul]

theorem phases_of_eigen (n : y≠0) (l : level y) (t : F) (h : profile y (dir 1 t)=1) :
    clockPhases y := by
  obtain ⟨c,u,a⟩ := (visibility_one n).mp h
  obtain ⟨v,b,g⟩ := (shift_test _ _ _).mp a
  have z : y (wire 0)≠0 := by
    intro e
    apply n
    funext i
    exact norm_eq_zero.mp (by rw [l i (wire 0),e,norm_zero])
  have e : ch (t*2)*ch t=1 := by rw [← ch_add,mul_two,triple_zero,ch_0]
  have j : c^3=1 := by
    apply mul_right_cancel₀ z
    calc
      _ = c*(c*(c*y (wire 0))) := by ring
      _ = ch (t*2)*ch t*y (wire 0) := by rw [← v,← g,mul_left_comm,← b,← mul_assoc]
      _ = _ := by rw [e]
  obtain ⟨i,_,d⟩ := StrangeLift.cube_roots c j
  rw [← ch_nat] at d
  refine ⟨t-(i:F),i,mul_left_cancel₀ u ?_,by rw [v,d]⟩
  rw [← b,← mul_assoc,d,← ch_add,add_sub_cancel]

theorem flat_stabilizer (n : y≠0) (l : level y) : ¬magic y ↔ clockPhases y := by
  constructor
  · rw [magic_iff n]
    push Not
    rintro ⟨p,q,h⟩
    have d : profile y dz=0 := (clock_flat n).mpr l
    rcases (four_iff y 1).mp ⟨p,q,h⟩ with e|e|e|e
    · exact (zero_ne_one (d.symm.trans e)).elim
    · exact phases_of_eigen n l 0 e
    · rw [show dy=dir 1 1 by decide +kernel] at e;exact phases_of_eigen n l 1 e
    rw [show dw=dir 1 2 by decide +kernel] at e;exact phases_of_eigen n l 2 e
  rintro ⟨r,s,a,b⟩ m
  have k : shift (lab 1 (dir 1 (s+r))) y=ch s • y := by
    rw [shift_test]
    refine ⟨b,by rw [a,ch_add,mul_assoc],?_⟩
    have e : (s+r)*2+r=s+s := by
      rw [mul_two]
      linear_combination triple_zero r
    rw [a,b,← mul_assoc,← mul_assoc,← ch_add,e,ch_add]
  have t := (lab 1).injective ((m _ (eigen_mem n k)).trans (map_zero _).symm)
  exact one_ne_zero (congrFun (congrArg Prod.fst t) 0 : (1:F)=0)

end

end Ternary
#print axioms Ternary.flat_stabilizer
