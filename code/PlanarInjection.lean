import PlanarFive
open Finset Coherent RootMoments
namespace Planar.Switch
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def rootTest (d t : F) (e : Labels p) (u : Fˣ) (b w : F) :=
  ∑ z, inject (e 0) t t (-d) z *
    ∑ r, inject (rescale u (e 2)) w w 0 r * inject (rescale u (e 3)) (factor d b) z 0 r

theorem coupled (d t : F) (e : Labels p) (u : Fˣ) (b w : F) :
    rootTest d t e u b w =
      if w^2 = arg d (scratch d t e) (u.val*drift e) b then
        tag (e 0) t t * tag (rescale u (e 2)) w w *
          tag (rescale u (e 3)) (factor d b) (scratch d t e)
      else 0 := by
  have z : -d+t*t+e 0 2=scratch d t e := by rw [scratch]; ring
  have eq : (0:F)+w*w+rescale u (e 2) 2 =
      0+factor d b*scratch d t e+rescale u (e 3) 2 ↔
      w^2 = arg d (scratch d t e) (u.val*drift e) b := by
    change 0+w*w+u.val*e 2 2=0+factor d b*scratch d t e+u.val*e 3 2 ↔ _
    unfold factor arg drift
    constructor <;> intro h <;> linear_combination h
  rw [rootTest,sum_eq_single (scratch d t e)]
  · rw [addition,z,if_pos rfl,sum_eq_single (0+w*w+rescale u (e 2) 2)]
    · rw [addition,if_pos rfl,addition]
      simp only [eq,tag,mul_ite,mul_zero,mul_assoc]
    · intro r _ hr; rw [addition,if_neg hr,zero_mul]
    · simp
  · intro z' _ hz'; rw [addition,z,if_neg hz',zero_mul]
  · simp

def trialBit (d t : F) (e : Labels p) (u v : Fˣ) (b D E : F) :=
  inject (rescale v (e 1)) b b 0 b *
    ((∑ w, rootTest d t e u b w) * inject (e 4) (-2*b) D D E) / 2

theorem bit_eq (d t : F) (e : Labels p) (u v : Fˣ) (b D E : F) :
    trialBit d t e u v b D E =
      if E=(1-2*b)*D+e 4 2 then engine d t e u v b D else 0 := by
  have eq : b = 0+b*b+rescale v (e 1) 2 ↔ b^2-b=v.val*defect e := by
    change b = 0+b*b+v.val*e 1 2 ↔ _
    unfold defect
    constructor <;> intro h <;> linear_combination -h
  rw [trialBit,addition,addition,engine,coeff]
  simp only [eq,show D + -2*b*D+e 4 2 = (1-2*b)*D+e 4 2 by ring]
  by_cases h : E=(1-2*b)*D+e 4 2
  · by_cases k : b^2-b=v.val*defect e
    · rw [if_pos h,if_pos h,if_pos k,if_pos k]
      simp only [coupled,← sum_filter,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
      apply sum_congr rfl
      intro w _
      unfold theta tag
      ring
    · simp [k,h]
  · simp [h]

def body (d t : F) (e : Labels p) (a : Choices F) (x y : Pair F) :=
  if sumD x = sumD y then
    ∑ b, χ (b*a.2.2.2) * (χ ((difD y-(1-2*b)*difD x)*a.2.2.1) *
      trialBit d t e a.1 a.2.1 b (difD y) (difD x))
  else 0

theorem gate_eq (d t : F) (e : Labels p) (a : Choices F) (x y : Pair F) :
    gate d t e a x y = χ (-(digit d t*a.2.2.2)) * body d t e a x y := by
  simp only [gate,liftK,witnessK,body,bit_eq]

theorem scaled_component (a : Fˣ) (e : Label p) (u v k : F) :
    component (rescale a e) u v k = component e (a.val⁻¹*u) v (a.val*k) := by
  unfold component
  congr 1
  change u*v*k+a.val⁻¹*e 0*u+e 1*v+a.val*e 2*k = _
  have ha : a.val ≠ 0 := a.ne_zero
  field_simp
end
end Planar.Switch
#print axioms Planar.Switch.gate_eq

