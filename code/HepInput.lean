import HepDot

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}

def single (x y : ℂ) (a : B) := if a=0 then x else y
@[simp] theorem single_zero (x y : ℂ) : single x y 0=x := rfl
@[simp] theorem single_one (x y : ℂ) : single x y 1=y := rfl

theorem single_pair (ψ : Inp) : single (ψ 0) (ψ 1)=ψ := by
  funext i;rcases AbelPauli.bits i with rfl|rfl <;> rfl

theorem pair_mass (ψ : Inp) : mass ψ=Complex.normSq (ψ 0)+Complex.normSq (ψ 1) := by
  have t : (univ:Finset B)={0,1} := by decide
  simp [mass,t,Complex.normSq_eq_norm_sq]

theorem magic (n : ψ≠0) : SevenLinear.F (ψ 0) (ψ 1)≠0 ↔ ¬Ray ψ := by
  rw [bit_magic n,SevenLinear.F,show ψ 0*ψ 1*(ψ 0^4-ψ 1^4)=ψ 0^5*ψ 1-ψ 0*ψ 1^5 by ring]

def input (x y : ℂ) := copies 7 (single x y)

theorem countL (z : Space n) :
    (∑ i, (1-(z i).val))+count z=n := by
  have h (i : Fin n) : 1-(z i).val+(z i).val=1 := by
    have t := (z i).val_lt
    omega
  rw [count,← sum_add_distrib];simp [h]

theorem count_le (z : Space n) : count z≤n := by have := countL z;omega

theorem product (ψ : Inp) (z : Space n) :
    copies n ψ z=ψ 0^(n-count z)*ψ 1^count z := by
  have e (i : B) : ψ i=ψ 0^(1-i.val)*ψ 1^i.val := by
    rcases AbelPauli.bits i with rfl|rfl
    · change ψ 0=ψ 0^1*ψ 1^0;simp
    change ψ 1=ψ 0^0*ψ 1^1;simp
  have k : (∑ i, (1-(z i).val))=n-count z := Nat.eq_sub_of_add_eq (countL z)
  rw [copies,← k,count,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => e _

theorem input_at (x y : ℂ) (w : ℕ) : input x y (bin 7 w)=x^(7-wt w)*y^wt w := by
  rw [input,product,single_zero,single_one,count7]

theorem input_scale (x y c : ℂ) : input (c*x) (c*y)=c^7 • input x y := by
  funext w
  simp only [input,product,single_zero,single_one,mul_pow,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (count_le w)]

theorem input_of (ψ : Inp) : input (ψ 0) (ψ 1)=copies 7 ψ := by rw [input,single_pair]

end

end Heptad
#print axioms Heptad.magic
#print axioms Heptad.product
#print axioms Heptad.input_scale
