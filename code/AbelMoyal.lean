import AbelCollision
import PauliStep
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

theorem cross_sum (a b c d : X → ℂ) :
    ∑ u : Label X, conj (bracket a (shift u b))*bracket c (shift u d) =
      Fintype.card X * (bracket c a * bracket b d) := by
  have k (v : X) :
      (∑ l : Dual X, conj (bracket a (shift (v,l) b))*bracket c (shift (v,l) d)) =
       (Fintype.card X:ℂ)*∑ x, (conj (c x)*a x)*(conj (b (x+v))*d (x+v)) := by
    let t (l : Dual X) (s : X × X) := l (s.2-s.1) *
      ((conj (c s.2)*a s.1)*(conj (b (s.1+v))*d (s.2+v)))
    calc
      _ = ∑ l, ∑ s, t l s := by
        refine sum_congr rfl (fun l _ => ?_)
        rw [bracket,bracket,map_sum,sum_mul_sum,Fintype.sum_prod_type]
        refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
        simp only [t,← phase_diff,shift,map_mul,starRingEnd_self_apply]
        ring
      _ = _ := by
        rw [sum_comm]
        simp only [t,← Finset.sum_mul,AddChar.sum_apply_eq_ite,sub_eq_zero,
          Fintype.sum_prod_type]
        simp [ite_mul,mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [k,← mul_sum]
  congr 1
  rw [sum_comm]
  have e (x : X) : ∑ v, conj (b (x+v))*d (x+v) = bracket b d :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => conj (b y)*d y)
  simp only [← Finset.mul_sum,e,← Finset.sum_mul]
  rfl

theorem skew_conj (u v : Label X) : skew u v = conj (skew v u) := by
  rw [skew_swap,AddChar.map_neg_eq_conj]

theorem translated (f : X → ℂ) (u v : Label X) :
    coeff (shift v f) u = skew u v * coeff f u := by
  rw [coeff,swap,bracket_scale,shift_bracket,coeff]

theorem self_transform (f : X → ℂ) (v : Label X) :
    ∑ u, skew v u * (energy f u:ℂ) = (Fintype.card X:ℝ) * (energy f v:ℂ) := by
  have t := cross_sum (shift v f) (shift v f) f f
  change ∑ u, conj (coeff (shift v f) u)*coeff f u =
    Fintype.card X * (coeff f v * bracket (shift v f) f) at t
  simp only [translated,map_mul,← skew_conj,mul_assoc,Complex.conj_mul'] at t
  rw [← bracket_symm f (shift v f)] at t
  change _ = _ * (coeff f v * conj (coeff f v)) at t
  simpa only [energy,Complex.ofReal_pow,Complex.ofReal_natCast,mul_comm (coeff f v),
    Complex.conj_mul'] using t

def mask (H : AddSubgroup (Label X)) (u : Label X) : ℝ :=
  if u ∈ perp H then 1 else 0

theorem mask_sum (H : AddSubgroup (Label X)) (u : Label X) :
    ∑ v : H, skew u v = (Fintype.card H:ℂ)*mask H u := by
  change (∑ v : H, ((skew u).compAddMonoidHom H.subtype) v) = _
  rw [AddChar.sum_eq_ite]
  simp only [mask,AddChar.eq_zero_iff,AddChar.compAddMonoidHom_apply,
    AddSubgroup.subtype_apply,Subtype.forall,mem_perp]
  split <;> simp

variable {H : AddSubgroup (Label X)}
def Lift.A (l : Lift H) (f : X → ℂ) := ∑ w, mass (l.proj w f)^2

theorem Lift.marginal (l : Lift H) (f : X → ℂ) :
    ∑ u, mask H u * energy f u = Fintype.card X * l.A f := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card H:ℝ) ≠ 0)
  rw [mul_left_comm (Fintype.card H:ℝ),Lift.A,l.collision]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sum,
    ← mul_assoc,← mask_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  simpa only [← skew_conj,map_sum,map_mul,Complex.conj_ofReal,map_natCast,Complex.ofReal_natCast]
    using congrArg conj (self_transform f u)

theorem Lift.pair_identity (l : Lift H) (hf : mass f=1) :
    (∑ h : H, ∑ u, energy f u * energy f (u+h.val)) =
      (Fintype.card H:ℝ)* ∑ v, mask H v * (energy f v)^2 ∧
    (∑ v, mask H v * (energy f v)^2) ≤ (Fintype.card X:ℝ)* l.A f := by
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [PauliMoment.mixed _ (by positivity) (energy f) (fun u v => skew u v)
      (fun v => (skew v).map_add_eq_mul) (self_transform f) skew_conj]
    rw [sum_comm]
    simp only [← sum_mul,mask_sum,Complex.ofReal_mul,Complex.ofReal_sum,
      Complex.ofReal_natCast,Complex.ofReal_pow,mul_sum,mul_assoc]
  rw [← l.marginal f]
  exact sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (sq_nonneg _) (energy_le hf u))
    (by unfold mask; split <;> norm_num))

end
end AbelPauli
#print axioms AbelPauli.self_transform
#print axioms AbelPauli.Lift.marginal
#print axioms AbelPauli.Lift.pair_identity
