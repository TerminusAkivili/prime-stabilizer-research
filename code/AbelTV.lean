import AbelBounded
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Real
omit [AddCommGroup X] in
theorem variation (hf : mass f=1) (hg : mass g=1) :
    (∑ x, |‖f x‖^2-‖g x‖^2|)^2 ≤ 4*(1-‖bracket f g‖^2) := by
  let u (x : X) := ‖f x‖
  let v (x : X) := ‖g x‖
  let b := ∑ x, u x*v x
  have e : ‖bracket f g‖ ≤ b := by
    apply (norm_sum_le _ _).trans
    exact le_of_eq (sum_congr rfl fun x _ => by simp [u,v])
  have a := sum_mul_sq_le_sq_mul_sq univ (fun x => |u x-v x|) (fun x => u x+v x)
  have s (x : X) : |u x-v x| * (u x+v x)=|‖f x‖^2-‖g x‖^2| := by
    conv_lhs => rhs; rw [← abs_of_nonneg (add_nonneg (norm_nonneg (f x)) (norm_nonneg (g x)))]
    rw [← abs_mul,mul_comm,← sq_sub_sq]
  have m : ∑ x, |u x-v x|^2 = 1+1-2*b := by
    simp only [sq_abs,sub_sq,two_mul,add_mul,sum_add_distrib,sum_sub_distrib]
    change (∑ x,u x^2)-(b+b)+(∑ x,v x^2)=_
    rw [show ∑ x,u x^2=1 from hf,show ∑ x,v x^2=1 from hg]
    ring
  have n : ∑ x, (u x+v x)^2 = 1+1+2*b := by
    simp only [add_sq,two_mul,add_mul,sum_add_distrib]
    change (∑ x,u x^2)+(b+b)+(∑ x,v x^2)=_
    rw [show ∑ x,u x^2=1 from hf,show ∑ x,v x^2=1 from hg]
    ring
  simp only [s,m,n] at a
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) e 2]

omit [AddCommGroup X] in
theorem event_error (hf : mass f=1) (hg : mass g=1) (P : X → Prop) :
    |(∑ x, if P x then ‖f x‖^2 else 0) - (∑ x, if P x then ‖g x‖^2 else 0)| ≤
      √(1-‖bracket f g‖^2) := by
  let h (x : X) := if P x then (1:ℝ) else -1
  let a (x : X) := ‖f x‖^2-‖g x‖^2
  have t (x : X) : h x*a x = 2*((if P x then ‖f x‖^2 else 0)-
      (if P x then ‖g x‖^2 else 0)) - a x := by
    by_cases k : P x <;> simp [h,a,k]
    ring
  have k : ∑ x,a x=0 := by
    unfold a
    rw [sum_sub_distrib];change mass f-mass g=0;rw [hf,hg,sub_self]
  have e := Finset.abs_sum_le_sum_abs (fun x => h x*a x) univ
  have he (x : X) : |h x*a x|=|a x| := by rw [abs_mul];simp [h,apply_ite abs]
  simp only [he] at e
  conv_lhs at e =>
    rhs; arg 2; ext x;rw [t]
  rw [sum_sub_distrib,k,sub_zero,← mul_sum,sum_sub_distrib,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  apply Real.le_sqrt_of_sq_le
  have q := (pow_le_pow_left₀ (by positivity) e 2).trans (variation hf hg)
  nlinarith

end
end AbelPauli
#print axioms AbelPauli.event_error
