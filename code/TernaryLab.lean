import TernaryReward
import AbelWinning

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

@[simp] theorem cardW (n : ℕ) : Fintype.card (W n)=3^n := by simp [W,F]

theorem elementary (n : ℕ) : Elementary 3 (W n) := by
  intro x;funext i
  change 3 • x i=0
  rw [nsmul_eq_mul,show ((3:ℕ):F)=0 by decide,zero_mul]

def axis (j : Fin n) : W n := fun i => if i=j then 1 else 0

@[simp] theorem axis_dot (x : W n) (j : Fin n) : dot (axis j) x=x j := by
  simp [axis,dot,ite_mul]

@[simp] theorem dot_axis (x : W n) (j : Fin n) : dot x (axis j)=x j := by rw [dot_flip,axis_dot]

@[simp] theorem lin_axis {M : Type} [AddCommGroup M] [Module F M]
    (a : Fin r → M) (j : Fin r) : lin a (axis j)=a j := by simp [lin_apply,axis,ite_smul]

theorem dot_add' (x y z : W n) : dot x (y+z)=dot x y + dot x z := by
  simp [dot,mul_add,sum_add_distrib]

@[simp] theorem dot_neg (x y : W n) : dot (-x) y= -dot x y := by simp [dot]
@[simp] theorem dot_neg' (x y : W n) : dot x (-y)= -dot x y := by simp [dot]

def frequency (n : ℕ) : W n →+ Dual (W n) where
  toFun v := {
    toFun x := ch (dot v x)
    map_zero_eq_one' := by simp [dot]
    map_add_eq_mul' x y := by rw [dot_add',ch_add] }
  map_zero' := by ext x : 1; simp [dot]
  map_add' x y := by ext t : 1;exact (congrArg ch (dot_add _ _ _)).trans (ch_add _ _)

theorem frequency_bij (n : ℕ) : Function.Bijective (frequency n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,AddChar.card_eq.symm⟩
  intro x y h;funext i
  simpa using (ch_inj (show ch (dot x (axis i))=ch (dot y (axis i)) from
    DFunLike.congr_fun h _))

def lab (n : ℕ) : V n ≃+ Label (W n) :=
  (AddEquiv.neg (W n)).prodCongr (AddEquiv.ofBijective _ (frequency_bij n))

theorem skew_lab (u v : V n) : skew (lab n u) (lab n v)=ch (-area u v) := by
  change ch (dot v.2 (-u.1))*ch (dot u.2 (- -v.1))=_
  rw [neg_neg,dot_neg',dot_flip v.2,← ch_add,area,neg_sub,sub_eq_neg_add]

def group (k : Fin r → V n) :=
  (((lab n).toAddMonoidHom).comp (lin k).toAddMonoidHom).range

theorem group_iff : lab n v∈group k ↔ ∃ x,v=lin k x := by
  change (∃ x,lab n (lin k x)=lab n v) ↔ _
  simp only [(lab n).injective.eq_iff,eq_comm]

theorem row_mem (k : Fin r → V n) (i : Fin r) : lab n (k i) ∈ group k :=
  group_iff.mpr ⟨axis i,(lin_axis k i).symm⟩

theorem perp_iff : lab n v ∈ perp (group k) ↔ ∀ i,area (k i) v=0 := by
  constructor
  · intro h i
    have e := h _ (row_mem k i)
    rwa [skew_lab,ch_eq_one,neg_eq_zero] at e
  intro h u hu
  obtain ⟨w,rfl⟩ := (lab n).surjective u
  obtain ⟨y,rfl⟩ := group_iff.mp hu
  rw [skew_lab,ch_eq_one,neg_eq_zero,area_lin]
  simp [h]

end

end Ternary
#print axioms Ternary.skew_lab
#print axioms Ternary.perp_iff
