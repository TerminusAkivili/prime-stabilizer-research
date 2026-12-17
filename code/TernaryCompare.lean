import TernaryTargets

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
variable {i j : Target}

theorem order_flat (b c d : ℤ) {x y z : ℤ} (a : x≠0) (h : y≠0) (k : z≠0) :
    orderOK 0 b c d x y z=rot b c d x y z := by
  have i : 0≠x := a.symm
  have j : 0≠y := h.symm
  have t : 0≠z := k.symm
  simp [orderOK,rot,show (0==x)=false by simpa using i,
    show (0==y)=false by simpa using j,show (0==z)=false by simpa using t]

theorem grid_eq (h : OnGrid m y) (z : 0<m) (p : L) (d b : ℤ) (e : d≠0) :
    d*grid m y p=b*(m*m) ↔ profile y p=(b:ℝ)/d := by
  rw [← Int.cast_inj (α:=ℝ),Int.cast_mul,h,Int.cast_mul,Int.cast_mul,← sq,
    mul_left_comm,mul_comm (b:ℝ),mul_right_inj' (by positivity : (m:ℝ)^2≠0),
    mul_comm,eq_div_iff (by exact_mod_cast e)]

theorem grid_order (h : OnGrid m y) (z : 0<m) (f : profile y dz=0)
    (d b c e : ℤ) (d0 : d≠0) (b0 : b≠0) (c0 : c≠0) (e0 : e≠0) :
    orderOK (d*grid m y dz) (d*grid m y dx) (d*grid m y dy) (d*grid m y dw)
      (b*(m*m)) (c*(m*m)) (e*(m*m)) = true ↔
      Cycle3 ⟨(b:ℝ)/d,c/d,e/d⟩ (tripleP y) := by
  have t := mul_ne_zero z.ne' z.ne'
  rw [(h.eq0 z dz).mpr f,mul_zero,order_flat _ _ _ (mul_ne_zero b0 t)
    (mul_ne_zero c0 t) (mul_ne_zero e0 t)]
  simp only [rot,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    grid_eq h z _ d _ d0,Cycle3,StrangeClassify.rotate,tripleP,Three.mk.injEq,or_assoc,and_assoc]

def idx : Target → ℕ
  | .R => 1
  | .T => 2
  | .U => 3

theorem tag_flat (a : OnGrid m y) (z : 0<m) (f : profile y dz=0) (t : tag m y≠0) :
    tag m y=(if Cycle3 (goalP .R) (tripleP y) then 1
      else if Cycle3 (goalP .T) (tripleP y) then 2
      else if Cycle3 (goalP .U) (tripleP y) then 3 else 4) := by
  have r := grid_order a z f 9 1 4 4 (by decide) (by decide) (by decide) (by decide)
  have p := grid_order a z f 49 9 4 36 (by decide) (by decide) (by decide) (by decide)
  have q := grid_order a z f 49 9 36 4 (by decide) (by decide) (by decide) (by decide)
  norm_num only [one_mul,Int.cast_ofNat,Int.cast_one] at r p q
  simp only [tag,measure,kind,← show dy=dx+dz from rfl,← show dw=dx+2 • dz from rfl] at t ⊢
  split
  · rename_i h;rw [if_pos h] at t;contradiction
  simp only [goalP,r,p,q]
  split_ifs <;> rfl

end

end Ternary
#print axioms Ternary.tag_flat
