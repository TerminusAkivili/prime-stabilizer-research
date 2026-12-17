import WeylMass
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

abbrev Dual (X : Type) [AddCommGroup X] := AddChar X ℂ
abbrev Label (X : Type) [AddCommGroup X] := X × Dual X

def shift (u : Label X) (f : X → ℂ) (x : X) := u.2 x*f (x+u.1)
def coeff (f : X → ℂ) (u : Label X) := bracket f (shift u f)
def energy (f : X → ℂ) (u : Label X) := ‖coeff f u‖^2
def alpha (f : X → ℂ) := (∑ u : Label X, energy f u ^ 2) / (Fintype.card X:ℝ)


theorem phase_diff (l : Dual X) (x t : X) : conj (l x) * l t = l (t-x) := by
  rw [sub_eq_neg_add,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

theorem transform (f : X → ℂ) :
    (∑ l : Dual X, ‖∑ x, l x*f x‖^2) =
      (Fintype.card X:ℝ) * mass f := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',map_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  let t (l : Dual X) (s : X × X) := l (s.2-s.1) * (conj (f s.1)*f s.2)
  calc
    _ = ∑ l, ∑ s, t l s := by
      refine sum_congr rfl (fun l _ => ?_)
      rw [sum_mul_sum,Fintype.sum_prod_type]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      unfold t
      rw [← phase_diff,map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [t,← Finset.sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,
        Fintype.sum_prod_type]
      simp [mass,ite_mul,Complex.conj_mul',mul_sum]

theorem shift_mass (u : Label X) (f : X → ℂ) : mass (shift u f) = mass f := by
  simp only [mass,shift,norm_mul,AddChar.norm_apply,one_mul]
  exact Equiv.sum_comp (Equiv.addRight _) (fun x => ‖f x‖^2)

theorem shift_bracket (u : Label X) (f g : X → ℂ) :
    bracket (shift u f) (shift u g) = bracket f g := by
  apply Fintype.sum_equiv (Equiv.addRight u.1)
  intro x
  simp only [shift,map_mul,Equiv.coe_addRight]
  rw [mul_mul_mul_comm,Complex.conj_mul',AddChar.norm_apply]
  simp

theorem parseval (f g : X → ℂ) :
    (∑ u : Label X, ‖bracket f (shift u g)‖^2) =
      Fintype.card X * (mass f * mass g) := by
  have e (a : X) : (∑ l : Dual X, ‖bracket f (shift (a,l) g)‖^2) =
      Fintype.card X * (∑ x, ‖f x‖^2 * ‖g (x+a)‖^2) := by
    simpa [bracket,shift,mass,mul_left_comm,mul_pow] using
      transform (fun x => conj (f x)*g (x+a))
  rw [Fintype.sum_prod_type]
  simp only [e,← mul_sum]
  congr 1
  rw [sum_comm]
  have h (x : X) : ∑ a, ‖g (x+a)‖^2 = mass g :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖g y‖^2)
  simp only [← Finset.mul_sum,h,← Finset.sum_mul]
  rfl

theorem total (hf : mass f=1) :
    (∑ u : Label X, energy f u) = Fintype.card X := by
  simpa only [hf,one_mul,mul_one] using parseval f f

theorem energy_le (hf : mass f=1) (u : Label X) : energy f u ≤ 1 := by
  have t := Fidelity.cauchy f (shift u f)
  rwa [shift_mass,hf,one_mul] at t

theorem alpha_nn  (f : X → ℂ) :
    0 ≤ alpha f := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem alpha_le (hf : mass f=1) : alpha f ≤ 1 := by
  rw [alpha,div_le_iff₀ (by positivity),one_mul,← total hf]
  exact sum_le_sum (fun u _ => pow_two (energy f u) ▸
    mul_le_of_le_one_right (sq_nonneg _) (energy_le hf u))

theorem alpha_scale  (f : X → ℂ) (c : ℂ) :
    alpha (c • f) = (‖c‖^2)^4 * alpha f := by
  have e (u : Label X) : shift u (c • f) = c • shift u f := by
    funext x
    simp [shift,mul_left_comm]
  simp only [alpha,energy,coeff,e,bracket_scale_left,bracket_scale,norm_mul,
    RCLike.norm_conj,mul_div_assoc',Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)
end
end AbelPauli
#print axioms AbelPauli.parseval
#print axioms AbelPauli.alpha_le
