import TernaryWire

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

def inv (a b : ℝ) : ℕ := if a>b then 1 else 0

def cmpSign (a b : ℝ) : ℤ := if a=b then 0 else (-1)^inv a b

theorem reverse_sign (a b : ℝ) : cmpSign b a= -cmpSign a b := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp [cmpSign,inv,h.ne,h.ne',h,not_lt.mpr h.le]
  · simp [cmpSign]
  simp [cmpSign,inv,h.ne,h.ne',h,not_lt.mpr h.le]

def quadSign (a b c d : ℝ) :=
  cmpSign a b*cmpSign a c*cmpSign a d*cmpSign b c*cmpSign b d*cmpSign c d

def quadData (a b c d : ℝ) : Multiset ℝ × ℤ := (↑[a,b,c,d],quadSign a b c d)

theorem data_roll (a b c d : ℝ) : quadData a c d b=quadData a b c d := by
  apply Prod.ext
  · exact Multiset.coe_eq_coe.mpr (.cons a ((List.Perm.cons c (.swap b d [])).trans
      (.swap b c _)))
  change quadSign a c d b=quadSign a b c d
  rw [quadSign,quadSign,reverse_sign b c,reverse_sign b d]
  ring

theorem data_switch (a b c d : ℝ) : quadData b a d c=quadData a b c d := by
  apply Prod.ext
  · exact Multiset.coe_eq_coe.mpr (.swap' a b (.swap c d []))
  change quadSign b a d c=quadSign a b c d
  rw [quadSign,quadSign,reverse_sign a b,reverse_sign c d]
  ring

def frameData (y : Q → ℂ) (x z : L) :=
  quadData (profile y z) (profile y x) (profile y (x+z)) (profile y (x+2 • z))

theorem step_data (y : Q → ℂ) (a : L × L) (b : Bool) :
    frameData y (step b a).1 (step b a).2=frameData y a.1 a.2 := by
  rcases a with ⟨x,z⟩
  cases b
  · change frameData y (x+z) z=_
    have t : x+z+2 • z=x := by rw [twice,add_neg_cancel_right]
    simp only [frameData,t,show x+z+z=x+2 • z by rw [two_smul,add_assoc],data_roll]
  · change frameData y z (-x)=frameData y x z
    have t : z+-x= -(x+2 • z) := by rw [twice];abel
    have u : z+2 • (-x)=x+z := by rw [twice];abel
    rw [frameData,frameData,t,u,profile_neg,profile_neg,data_switch]

theorem path_data (y : Q → ℂ) (a : L × L) (l : List Bool) :
    frameData y (path a l).1 (path a l).2=frameData y a.1 a.2 := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [path,step_data,ih]

theorem data_eq (y : Q → ℂ) (x z : L) (e : area x z=1) :
    frameData y x z=frameData y dx dz := by
  obtain ⟨a,b,rfl⟩ := line_onto x
  obtain ⟨c,d,rfl⟩ := line_onto z
  rw [area_one] at e
  obtain ⟨t,_,q⟩ := List.any_eq_true.mp (all_bases a b c d e)
  have h := path_data y (dx,dz) t
  rw [path_map,eq_of_beq q] at h
  rw [line_split a b,line_split c d]
  exact h

theorem orbit_data (h : Orbit y y') : frameData y dx dz=frameData y' dx dz := by
  obtain ⟨T,c,n,rfl⟩ := h
  rw [← data_eq (c • T.map y) (axisMap T dx) (axisMap T dz) ((axis_area _ _ _).trans area_xz)]
  simp only [frameData,← map_add,← map_nsmul,profile_scale n,profile_move]

def P (y : Q → ℂ) := [profile y dz,profile y dx,profile y dy,profile y dw]

theorem perm_P (h : Orbit y y') : (P y).Perm (P y') :=
  Multiset.coe_eq_coe.mp (congrArg Prod.fst (orbit_data h))

end

end Ternary
#print axioms Ternary.perm_P
#print axioms Ternary.orbit_data
