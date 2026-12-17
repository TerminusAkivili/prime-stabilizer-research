import TernaryTriple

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

def lineSum (u : T) (j : F) := let v := StrangeCubic.dif u
  v.x+ch j*v.y+ch (j*2)*v.z

theorem ket_coeff (u : T) (t : F) :
    coeff (ket u) (lab 1 (dir 1 t)) = ch t*lineSum u t := by
  have e (j : F) : shift (lab 1 (dir 1 t)) (ket u) (wire j)=ch (t*j)*ket u (wire (j+ -1)) := by
    change ch (dot (wire t) (wire j))*ket u (wire j+ -wire 1)=_
    rw [dot_one,map_add,map_neg]
  have c : ch t*ch t=ch (t*2) := by rw [← ch_add,mul_two]
  have d : ch t*ch (t*2)=1 := by rw [← ch_add,mul_two,← add_assoc,triple_zero,ch_0]
  rw [coeff,bracket,wire_sum]
  simp only [e,zero_add,show (-1:F)=2 by decide,show (1:F)+2=0 by decide,show (2:F)+2=1 by decide,
    ket0,ket1,ket2,mul_zero,mul_one,ch_0,one_mul,lineSum,StrangeCubic.dif]
  linear_combination -(conj u.z*u.y)*c - (conj u.x*u.z)*d

theorem ket_score (a : Flat u) (t : F) :
    profile (ket u) (dir 1 t) = Complex.normSq (lineSum u t)/9 := by
  rw [profile,visibility,energy,ket_coeff,ket_mass a,← Complex.normSq_eq_norm_sq,
    map_mul,ch_abs,one_mul]
  norm_num

def tripleP (y : Q → ℂ) : Three ℝ := ⟨profile y dx,profile y dy,profile y dw⟩

theorem tripleP_eq (a : Flat u) :
    tripleP (ket u)=⟨(StrangeCubic.spec u).x/9,(StrangeCubic.spec u).y/9,
      (StrangeCubic.spec u).z/9⟩ := by
  rw [tripleP,show dx=dir 1 0 by rfl,show dy=dir 1 1 by decide +kernel,
    show dw=dir 1 2 by decide +kernel,ket_score a,ket_score a,ket_score a]
  simp only [lineSum,zero_mul,one_mul,ch_0,ch_1,ch_2,show (2:F)*2=1 by decide,
    StrangeFourier.sq_bar]
  rfl

theorem tripleP_inj (a : Flat u) (b : Flat u') (e : tripleP (ket u)=tripleP (ket u')) :
    StrangeCubic.spec u=StrangeCubic.spec u' := by
  rw [tripleP_eq a,tripleP_eq b] at e
  cases h : StrangeCubic.spec u
  cases h' : StrangeCubic.spec u'
  rw [h,h'] at e
  simp only [Three.mk.injEq,div_left_inj' (by norm_num : (9:ℝ)≠0)] at e
  rw [Three.mk.injEq];exact e

end

end Ternary
#print axioms Ternary.tripleP_eq
#print axioms Ternary.tripleP_inj
