/- Fourier proof of one Wigner update. The coordinates are a point u
of the quotient and the coefficients b,c of e,d respectively. -/
import StrangeFourier
import Mathlib.Tactic.FinCases
namespace StrangeWigner
open StrangePhase StrangeFourier Complex
open scoped ComplexConjugate
noncomputable section

abbrev F := Fin 3
def ch (s : F) := ω^s.val

theorem char_add (a b : F) : ch (a+b) = ch a * ch b := by
  unfold ch
  rw [← pow_add]
  apply pow_eq
  exact (by decide : ∀ x y : F, (x+y).val%3 = (x.val+y.val)%3) a b

theorem char_sub (a b : F) : ch a * ch (-b) = ch (a-b) := by
  rw [← char_add]
  exact congrArg ch ((by decide : ∀ x y : F, x + -y = x-y) a b)

theorem char_sq (a : F) : ch (2*a) = (ch a)^2 := by
  rw [show (2:F)*a = a+a from (by decide : ∀ t : F, 2*t=t+t) a,char_add,pow_two]

theorem sum3 {R : Type} [AddCommMonoid R] (f : F → R) :
    ∑ a, f a = f 0 + (f 1 + f 2) := by
  simp [Fin.sum_univ_succ]

theorem orthogonal (s b : F) :
    (∑ a : F, ch (a*(s-b))) = if b = s then 3 else 0 := by
  rw [sum3]
  rw [show (0:F)*(s-b) = 0 from (by decide : ∀ t : F, 0*t=0) _,
    show (1:F)*(s-b) = s-b from (by decide : ∀ t : F, 1*t=t) _,char_sq]
  have z : ch 0 = 1 := by simp [ch]
  rw [z]
  by_cases h : b=s
  · rw [if_pos h,h,show s-s = 0 from (by decide : ∀ t : F, t-t=0) _,z]
    norm_num
  · rw [if_neg h]
    have r : s-b = 1 ∨ s-b = 2 :=
      (by decide : ∀ x y : F, y ≠ x → x-y = 1 ∨ x-y = 2) s b h
    rcases r with r|r <;> rw [r]
    · change 1+(ω^1+(ω^1)^2)=0
      linear_combination quad
    · change 1+(ω^2+(ω^2)^2)=0
      rw [← pow_mul,show ω^(2*2)=ω^1 from pow_eq (by decide)]
      linear_combination quad

variable {V : Type} [Fintype V]
def bracket (B : V → V → F) (v u : V) (b c s t : F) := B v u + c*s - b*t
def lift (B : V → V → F) (W : V → F → F → ℂ) (v : V) (a : F) :=
  ∑ u, ∑ b, ∑ c, ch (-(bracket B v u 0 a b c)) * W u b c

def projected (B : V → V → F) (W : V → F → F → ℂ) (v : V) (s : F) :=
  (∑ a : F, ch (a*s) * lift B W v a)/3

def reduced (W : V → F → F → ℂ) (s : F) (u : V) := ∑ c, W u s c
def fourier (B : V → V → F) (w : V → ℂ) (v : V) := ∑ u, ch (-(B v u)) * w u

theorem factor (x a b c s : F) :
    ch (a*s) * ch (-(x + a*b - 0*c)) = ch (a*(s-b)) * ch (-x) := by
  rw [← char_add,← char_add]
  exact congrArg ch ((by decide +kernel : ∀ x a b c s : F,
      a*s + -(x+a*b-0*c) = a*(s-b) + -x) x a b c s)

/-- Substituting a Fourier representation into the commuting projector
formula retains exactly the syndrome slice. No sign condition on W. -/
theorem one_update (B : V → V → F) (W : V → F → F → ℂ) (v : V) (s : F) :
    projected B W v s = fourier B (reduced W s) v := by
  unfold projected lift bracket fourier reduced
  apply (div_eq_iff (by norm_num : (3:ℂ) ≠ 0)).2
  simp only [Finset.mul_sum,← mul_assoc,factor,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  have k (b : F) :
      (∑ a : F, ∑ c : F, ch (a*(s-b))*ch (-B v u)*W u b c) =
      if b=s then (∑ c, ch (-B v u) * W u s c * 3) else 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,orthogonal]
    by_cases h : b=s
    · subst b
      simp only [if_true]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp [h]
  simp_rw [k]
  simp

#print axioms one_update
end
end StrangeWigner
