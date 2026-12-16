/- The Eisenstein embedding, phase arithmetic, and infinite order by a
trace recurrence modulo seven. No classification or numerical bound is used. -/
import StrangePlan
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace StrangePhase
open StrangePlan Complex
open scoped ComplexConjugate
noncomputable section

def ω : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def ξ : ℂ := (-3-8*ω)/7

theorem quad : ω^2 + ω + 1 = 0 := by
  apply Complex.ext <;> norm_num [ω,pow_two,Complex.mul_re,Complex.mul_im]
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · ring

theorem cube : ω^3 = 1 := by linear_combination (ω-1)*quad

theorem bar : conj ω = -1-ω := by
  apply Complex.ext <;> norm_num [ω]

theorem barXi : conj ξ = (5+8*ω)/7 := by
  simp only [ξ,map_div₀,map_sub,map_neg,map_ofNat,map_mul,bar]
  ring

theorem unitXi : ξ * conj ξ = 1 := by
  rw [barXi,ξ]
  linear_combination (-64/49)*quad

theorem traceXi : ξ + conj ξ = 2/7 := by
  rw [barXi,ξ]
  ring

def traceSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n+2 => 2 * traceSeq (n+1) - 49 * traceSeq n

theorem trace_mod (n : ℕ) : traceSeq (n+1) % 7 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [traceSeq]
    omega

theorem trace_formula (a b : ℂ) (ha : a+b = 2) (hb : a*b = 49) (n : ℕ) :
    a^n + b^n = (traceSeq n : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [traceSeq]
  | one => simpa [traceSeq] using ha
  | more n h k =>
    rw [traceSeq, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← h, ← k]
    norm_num
    linear_combination (a^(n+1)+b^(n+1))*ha - (a^n+b^n)*hb

theorem infinite_order (n : ℕ) (hn : 0 < n) : ξ^n ≠ 1 := by
  intro h
  have hy : (conj ξ)^n = 1 := by rw [← map_pow,h,map_one]
  have h1 : 7*ξ + 7*conj ξ = 2 := by linear_combination 7 * traceXi
  have h2 : (7*ξ) * (7*conj ξ) = 49 := by linear_combination 49 * unitXi
  have f := trace_formula _ _ h1 h2 n
  rw [mul_pow,mul_pow,h,hy] at f
  have u : traceSeq n = 2 * (7:ℤ)^n := by
    apply (Int.cast_injective (α := ℂ))
    rw [← f]
    push_cast
    ring
  cases n with
  | zero => omega
  | succ k =>
    have z := trace_mod k
    rw [u,pow_succ] at z
    omega

def embed (x : E) : ℂ := (x.1:ℂ) + (x.2:ℂ)*ω

theorem embed_add (x y : E) : embed (plus x y) = embed x + embed y := by
  simp only [embed,plus,Int.cast_add]
  ring

theorem embed_mul (x y : E) : embed (times x y) = embed x * embed y := by
  simp only [embed,times,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination (- (x.2:ℂ) * (y.2:ℂ))*quad

theorem embed_sq (x : E) : (StrangePlan.sq x : ℝ) = normSq (embed x) := by
  simp only [StrangePlan.sq,embed,ω,Int.cast_add,Int.cast_sub,Int.cast_mul,normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im]
  linear_combination (-(x.2:ℝ)^2/4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem sq_nn (x : E) : 0 ≤ StrangePlan.sq x := by
  have h : 0 ≤ (StrangePlan.sq x : ℝ) := by rw [embed_sq]; exact normSq_nonneg _
  exact_mod_cast h

theorem embed_inj : Function.Injective embed := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have i := congrArg Complex.im h
  have r := congrArg Complex.re h
  simp only [embed,ω,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,zero_add,zero_mul,add_zero,sub_zero] at i r
  have hb : (b:ℝ) = (d:ℝ) := mul_right_cancel₀
    (div_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num))) (by norm_num)) i
  rw [hb] at r
  have ha := add_right_cancel r
  exact Prod.ext (Int.cast_injective (α := ℝ) ha) (Int.cast_injective (α := ℝ) hb)

theorem pow_reduced (n : ℕ) : ω^n = ω^(n%3) := by
  calc
    _ = ω^(n%3+3*(n/3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,cube,one_pow,mul_one]

theorem embed_phase (k : ℕ) (x : E) : embed (phase k x) = ω^k * embed x := by
  rw [pow_reduced]
  have t : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases t with h|h|h
  · simp [phase,h]
  · simp [phase,h,embed]
    linear_combination (-(x.2:ℂ))*quad
  · simp [phase,h,embed]
    linear_combination ((x.2:ℂ) - (x.1:ℂ) - (x.2:ℂ)*ω)*quad

#print axioms infinite_order
#print axioms embed_phase
end
end StrangePhase
