import TernaryInteger
import TernaryStrange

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

theorem moment (v : V n) :
    (mark v:ℂ) = 2^n*bracket (strange n) (disp v (strange n)) := by
  rw [← rawTensor_moment]
  conv_lhs =>
    rw [← Weyl.restore (rawTensor n),map_smul,bracket_scale_left,bracket_scale,
      ← mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,Weyl.amp_sq,mass_rawTensor]
  rw [Complex.ofReal_pow,Complex.ofReal_ofNat];rfl

theorem wave_bracket (a : Good k) (s : W r) (v : V n) (h : ∀ i,area (k i) v=0) :
    wave k s v=(2^n*3^r:ℂ)*
      bracket (strange n) (disp v ((sector a s).proj (strange n))) := by
  rw [on_sector,map_smul,map_sum,bracket_scale,bracket_summands,← mul_assoc,
    mul_assoc ((2:ℂ)^n),mul_inv_cancel₀ (pow_ne_zero r (by norm_num : (3:ℂ)≠0)),mul_one,mul_sum]
  apply sum_congr rfl
  intro x _
  have t : area v (lin k x)=0 := by rw [area_flip,area_lin];simp [h]
  rw [map_smul,disp_law,t,ch_0,one_smul,bracket_scale,moment,mul_left_comm]

theorem mass_code (a : Good k) (s : W r) :
    (massIndex k s:ℝ)=2^n*3^r*mass ((sector a s).proj (strange n)) := by
  apply Complex.ofReal_injective
  push_cast
  rw [massIndex_cast,wave_bracket a s 0,disp_zero,Code.mass_at]
  intro i;simp [area,dot]

theorem massIndex_nn (a : Good k) (s : W r) : 0≤massIndex k s := by
  suffices 0≤(massIndex k s:ℝ) by exact_mod_cast this
  rw [mass_code a]
  exact mul_nonneg (by positivity) (mass_nonneg _)

theorem mass_score (a : Good k) (m : n=r+1) (s : W r) :
    chance n (3*(massIndex k s).toNat) = mass ((sector a s).proj (strange n)) := by
  rw [chance,Nat.cast_mul,Nat.cast_ofNat,← Int.cast_natCast,Int.toNat_of_nonneg (massIndex_nn a s),
    mass_code a,div_eq_iff (by positivity),show (6:ℝ)=2*3 by norm_num,mul_pow,show (3:ℝ)^n=3^r*3 by rw [m,pow_succ]]
  ring

theorem mass_live (a : Good k) (s : W r) (m : (sector a s).proj (strange n)≠0) :
    0<massIndex k s := by
  suffices 0<(massIndex k s:ℝ) by exact_mod_cast this
  rw [mass_code a];exact mul_pos (by positivity) (mass_pos m)

end

end Ternary
#print axioms Ternary.wave_bracket
#print axioms Ternary.mass_score
