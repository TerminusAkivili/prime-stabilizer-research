/- Base case and line tests for the ternary Wigner convention. -/
import StrangeWigner
namespace StrangeSymbols
open StrangeWigner StrangePhase StrangeFourier Complex
open scoped ComplexConjugate
noncomputable section

def ket (j : F) : ℂ := if j=0 then 0 else if j=1 then 1 else -1
def atom (j k : F) : ℂ := if j=0 ∧ k=0 then -2 else 1
def wave (x z : F) :=
  ∑ j : F, conj (ket (j+x)) * ch (2*x*z+j*z) * ket j
def phaseSpace (x z : F) :=
  ∑ j : F, ∑ k : F, ch (-(x*k-z*j)) * atom j k
def base (x z : F) : ℂ := if x=0 ∧ z=0 then 2 else -1

theorem ch_formula (u : F) : ch u = if u=0 then 1 else if u=1 then ω else -1-ω := by
  fin_cases u
  · change ω^0 = 1; simp
  · change ω^1 = ω; simp
  · change ω^2 = -1-ω; linear_combination quad

set_option maxHeartbeats 3000000

theorem start (x z : F) : wave x z = base x z := by
  fin_cases x <;> fin_cases z <;>
    simp only [wave,sum3,base,ket,ch_formula] <;>
    norm_num [Fin.ext_iff,Fin.val_add,Fin.val_mul]

theorem transform (x z : F) : phaseSpace x z = 3 * wave x z := by
  rw [start]
  fin_cases x <;> fin_cases z <;>
    simp only [phaseSpace,sum3,base,atom,ch_formula] <;>
    norm_num [Fin.ext_iff,Fin.val_add,Fin.val_mul,Fin.val_neg,Fin.val_sub] <;> ring

def q (a b c : ℝ) := a^2+b^2+c^2-a*b-b*c-c*a

theorem line (a b c : ℝ) :
    normSq ((a:ℂ)+ω*b+conj ω*c) = q a b c := by
  apply Complex.ofReal_injective
  simp only [q,Complex.normSq_eq_conj_mul_self,ofReal_sub,ofReal_add,ofReal_pow,
    ofReal_mul,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [bar]
  linear_combination ((b:ℂ)*c*2-(b:ℂ)^2-(c:ℂ)^2)*quad

theorem flat (a b c : ℝ) : q a b c = 0 ↔ a = b ∧ b = c := by
  constructor
  · intro h
    have r : (a-b)^2+(b-c)^2+(c-a)^2=0 := by unfold q at h; linear_combination 2*h
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  · rintro ⟨rfl,rfl⟩; unfold q; ring

theorem extreme {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    q a b c = (a+b+c)^2 ↔ a = a+b+c ∨ b = a+b+c ∨ c = a+b+c := by
  have e : q a b c = (a+b+c)^2 ↔ a*b+b*c+c*a=0 := by
    unfold q
    constructor <;> intro h <;> linarith
  rw [e]
  constructor
  · intro h
    have x : a*b = 0 := by nlinarith [mul_nonneg hb hc,mul_nonneg hc ha]
    have y : b*c = 0 := by nlinarith [mul_nonneg ha hb,mul_nonneg hc ha]
    have z : c*a = 0 := by nlinarith [mul_nonneg hb hc,mul_nonneg ha hb]
    rcases mul_eq_zero.mp x with x|x <;> rcases mul_eq_zero.mp y with y|y <;>
      rcases mul_eq_zero.mp z with z|z <;> simp [x,y,z]
  · rintro (h|h|h)
    · rw [show b=0 by linarith,show c=0 by linarith]; ring
    · rw [show a=0 by linarith,show c=0 by linarith]; ring
    · rw [show a=0 by linarith,show b=0 by linarith]; ring

#print axioms transform
#print axioms line
#print axioms flat
#print axioms extreme
end
end StrangeSymbols
