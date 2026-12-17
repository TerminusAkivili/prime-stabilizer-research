import TernaryOptimal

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

def rawS (x : F) : ℂ := if x=0 then 0 else if x=1 then 1 else -1
def rawTensor (n : ℕ) := Fidelity.power (Fin n) rawS
def strange (n : ℕ) := Weyl.normalize (rawTensor n)

@[simp] theorem mass_rawTensor (n : ℕ) : mass (rawTensor n)=2^n := by
  simp only [mass,rawTensor,Fidelity.power,norm_prod,← prod_pow]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => F) (fun _ x => ‖rawS x‖^2),prod_const,card_univ,Fintype.card_fin,sum3]
  norm_num [rawS,show (2:F)≠1 by decide,show (2:F)≠0 by decide]

theorem mass_strange (n : ℕ) : mass (strange n)=1 :=
  Weyl.unit (fun e => (show (2:ℝ)^n≠0 by positivity)
    ((mass_rawTensor n).symm.trans ((mass_zero _).mpr e)))

theorem ch_2 : ch 2=ω^2 := rfl

theorem tiny (q p : F) :
    ch (q*p) * (∑ y,conj (rawS y)*(ch (p*y)*rawS (y+ -q))) =
    ((if q=0 ∧ p=0 then 2 else -1 : ℤ) : ℂ) := by
  rw [sum3]
  rcases casesF q with rfl|rfl|rfl <;> rcases casesF p with rfl|rfl|rfl <;>
    norm_num [rawS,show (2:F)≠1 by decide,show (2:F)≠0 by decide,
      show (2:F)*2=1 by decide,show (2:F)+ -1=1 by decide,show (1:F)+ -2=2 by decide,
      ch_2] <;> (try simp only [show (4:F)=1 by decide,show (-1:F)≠1 by decide,if_false,ch_1]) <;>
    first | linear_combination quad | linear_combination -cube | linear_combination cube | trivial

theorem ch_list {I : Type} (D : Finset I) (x : I → F) :
    ch (∑ i ∈ D,x i)=∏ i ∈ D,ch (x i) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D h e => rw [sum_insert h,prod_insert h,ch_add,e]

theorem rawTensor_moment (v : V n) : bracket (rawTensor n) (disp v (rawTensor n))=(mark v:ℂ) := by
  rw [disp_act,bracket_scale]
  let u (i : Fin n) (y : F) := conj (rawS y)*(ch (v.2 i*y)*rawS (y+ -v.1 i))
  have e : bracket (rawTensor n) (shift (lab n v) (rawTensor n)) = ∏ i,∑ y,u i y := by
    rw [Fintype.prod_sum (κ:=fun _ => F) u]
    apply sum_congr rfl
    intro x _
    change conj (∏ i,rawS (x i))*(ch (∑ i,v.2 i*x i)*∏ i,rawS (x i+ -v.1 i))=_
    rw [map_prod,ch_list,← prod_mul_distrib,← prod_mul_distrib]
  rw [e,gauge,dot,ch_list,← prod_mul_distrib,mark,Int.cast_prod]
  exact prod_congr rfl fun i _ => tiny _ _

end

end Ternary
#print axioms Ternary.tiny
#print axioms Ternary.rawTensor_moment
