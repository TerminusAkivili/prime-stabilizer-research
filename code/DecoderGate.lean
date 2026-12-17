import WeylTensor
import FidelityCompose

/- An affine chart of directions whose first shift coordinate is 1.
The decoder consists of a shear, a quadratic phase, and one Fourier
measurement. Every outcome is retained. -/
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl.Decode
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    {f : ZMod p × X → ℂ}
open PrimeFourier

abbrev Dir (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :=
  X × ZMod p × Dual p X

def phase (i : Dir p X) (s : F) (a : X) := s * (i.2.1*s+i.2.2 a)

def gate (i : Dir p X) (b : F) : Kernel (F × X) X :=
  fun z => normal F * (χ (z.1.1*b) * χ (phase i z.1.1 z.2)) *
    (if z.1.2=z.2+z.1.1 • i.1 then 1 else 0)

omit [Fintype X] in
theorem affine (i : Dir p X) : Gauss.Aff (fun z : (F × X) × X => z.2+z.1.1 • i.1) := by
  intro u v; simp [add_smul]; abel

theorem gaussian (i : Dir p X) (b : F) : Gauss.Form p (gate i b) := by
  apply Gauss.Form.mul
  · apply Gauss.Form.mul (Gauss.Form.const _ _)
    apply Gauss.Form.mul
    · exact Gauss.Form.phase (q:=fun z : (F × X) × X => z.1.1*b)
        (Gauss.Aff.quadratic (by intro x y; simp [add_mul]))
    · exact Gauss.Form.phase (q:=fun z : (F × X) × X => phase i z.1.1 z.2)
        (Gauss.Aff.times (f:=fun z : (F × X) × X => z.1.1) (g:=fun z : (F × X) × X => i.2.1*z.1.1+i.2.2 z.2)
          (by intro x y; simp) (by intro x y; simp; ring))
  · exact Gauss.Form.delta (p:=p) (a:=fun z : (F × X) × X => z.1.2)
      (by intro x y; simp) (affine i)

omit [Fintype X] in
theorem column (i : Dir p X) (s t : F) (x y a : X) :
    (∑ b, conj (gate i b ((s,x),a))*gate i b ((t,y),a)) =
      if (s,x)=(t,y) ∧ a=x-s • i.1 then 1 else 0 := by
  by_cases hx : x=a+s • i.1
  · by_cases hy : y=a+t • i.1
    · let d := conj (normal F)*normal F*(conj (χ (phase i s a))*χ (phase i t a))
      have e (b : F) :
          conj (gate i b ((s,x),a))*gate i b ((t,y),a) =
            d * (conj (χ (s*b))*χ (t*b)) := by
        simp only [gate,hx,hy,if_true,mul_one,map_mul,d]
        ring
      simp only [e,← Finset.mul_sum,Coherent.orthogonal χ (ZMod.isPrimitive_stdAddChar p)]
      by_cases h : s=t
      · subst t
        simp only [hx,hy,d,add_sub_cancel_right,if_true,and_self,Complex.conj_mul' (χ _),
          AddChar.norm_apply,Complex.ofReal_one,one_pow,mul_one]
        exact normal_gram _
      · simp [h]
    have hn : ¬((s,x)=(t,y) ∧ a=x-s • i.1) := by
      rintro ⟨e,_⟩
      simp only [Prod.mk.injEq] at e
      exact hy (by rw [← e.2,← e.1,hx])
    rw [if_neg hn]
    simp [gate,hy]
  have hh : a≠x-s • i.1 := fun h => hx ((eq_sub_iff_add_eq.mp h).symm)
  simp [gate,hx,hh]

theorem complete (i : Dir p X) : Gate p (gate i) := by
  refine ⟨gaussian i,?_⟩
  rintro ⟨s,x⟩ ⟨t,y⟩
  rw [sum_comm]
  simp only [column]
  by_cases h : (s,x)=(t,y) <;> simp only [h,true_and,false_and,↓reduceIte,
    sum_const_zero,sum_ite_eq',mem_univ]

def out (i : Dir p X) (b : F) (f : F × X → ℂ) := act (gate i b) f

theorem out_formula (i : Dir p X) (b : F) (f : F × X → ℂ) (x : X) :
    out i b f x = normal F * ∑ s, χ (s*b+phase i s x)*f (s,x+s • i.1) := by
  simp only [out,act,gate,Fintype.sum_prod_type,AddChar.map_add_eq_mul,Finset.mul_sum]
  refine sum_congr rfl (fun s _ => ?_)
  simp [mul_ite,ite_mul,mul_assoc]

theorem out_total (i : Dir p X) (f : F × X → ℂ) : ∑ b, mass (out i b f)=mass f :=
  (complete i).conserves f

theorem dir_card (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X]
    [Fintype X] : Fintype.card (Dir p X) = p * (Fintype.card X)^2 := by
  simp [Dir,ZMod.card,dual_card]; ring

end
end Weyl.Decode
#print axioms Weyl.Decode.complete
