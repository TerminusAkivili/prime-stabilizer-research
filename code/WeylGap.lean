import WeylMode
open Finset RankTransfer RegisterPath ComplexConjugate Fidelity
open scoped Classical
namespace Weyl
noncomputable section
attribute [local instance] Gauss.dualFinite
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
variable {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y] {f g : X → ℂ}

open Real

def gap (p : ℕ) : ℝ := sin (π/p)^2/16

theorem gap_pos (p : ℕ) [Fact p.Prime] : 0 < gap p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs : 0 < sin (π/p) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos h)
  unfold gap
  positivity

theorem phase_sep {z : F} (h : z ≠ 0) :
    4*sin (π/p)^2 ≤ ‖χ z - 1‖^2 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (1:ℝ) ≤ z.val := by
    have k : z.val ≠ 0 := by intro e; apply h; rw [← ZMod.natCast_zmod_val z,e,Nat.cast_zero]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k
  have hy : (z.val:ℝ)+1 ≤ p := by exact_mod_cast z.val_lt
  let x : ℝ := π/p
  have ha : 0 < x := by unfold x; positivity
  have hb : x*(p:ℝ)=π := div_mul_cancel₀ _ (by positivity)
  have hlo : x ≤ x*z.val := le_mul_of_one_le_right ha.le hx
  have hhi : x ≤ π-x*z.val := by
    nlinarith [mul_le_mul_of_nonneg_left hy ha.le]
  have hm : sin x ≤ sin (x*z.val) := by
    rcases le_total (x*z.val) (π/2) with h|h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hlo
    · rw [← sin_pi_sub (x*z.val)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hhi
  have he : χ z = Complex.exp (Complex.I * ((2*(x*z.val):ℝ):ℂ)) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    unfold x
    push_cast
    congr 1
    ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi ha.le (by linarith)
  change 4*sin x^2 ≤ _
  nlinarith [pow_le_pow_left₀ hs hm 2]

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem diff_bound (f g : X → ℂ) : mass (f-g) ≤ 2*(mass f+mass g) := by
  simp only [mass,Pi.sub_apply,← sum_add_distrib,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f i) (g i)) 2,
    sq_nonneg (‖f i‖-‖g i‖)]

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem residual (hf : mass f=1) (g : X → ℂ) :
    mass (g-bracket f g • f) = mass g - ‖bracket f g‖^2 := by
  rw [← distanceSq,distance_eq,bracket_scale,← bracket_symm f g,Complex.mul_conj',
    mass_scale,hf,← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem approx (hf : mass f=1) (u v : Label p X) :
    mass (shift u (shift v f) - (coeff f v * coeff f u) • f) ≤
      2*((1-energy f v)+(1-energy f u)) := by
  have h : shift u (shift v f) - (coeff f v * coeff f u) • f =
      shift u (shift v f - coeff f v • f) - (-coeff f v) • (shift u f - coeff f u • f) := by
    rw [shift_sub,shift_scale,neg_smul,smul_sub,smul_smul]; abel
  rw [h]
  apply (diff_bound _ _).trans
  rw [shift_mass,mass_scale,norm_neg]
  have e (w : Label p X) : mass (shift w f - coeff f w • f)=1-energy f w := by
    rw [coeff,residual hf,shift_mass,hf]; rfl
  rw [e,e]
  have t : ‖coeff f v‖^2 ≤ 1 := energy_le hf v
  gcongr
  exact mul_le_of_le_one_left (sub_nonneg.mpr (energy_le hf u)) t

theorem high_commute (hf : mass f=1) {u v : Label p X}
    (hu : 1-gap p < energy f u) (hv : 1-gap p < energy f v) :
    v.2 u.1 = u.2 v.1 := by
  by_contra hn
  let d := (coeff f v * coeff f u) • f
  have k := diff_bound (shift u (shift v f)-d) (shift v (shift u f)-d)
  rw [sub_sub_sub_cancel_right] at k
  have e : mass (shift u (shift v f)-shift v (shift u f)) = ‖χ (v.2 u.1-u.2 v.1)-1‖^2 := by
    have r (c : ℂ) (g : X → ℂ) : c • g - g = (c-1) • g := by rw [sub_smul,one_smul]
    rw [swap,r,mass_scale,shift_mass,shift_mass,hf,mul_one]
  rw [e] at k
  have s := approx hf v u
  rw [mul_comm (coeff f u)] at s
  unfold d at k
  unfold gap at hu hv
  linarith [phase_sep (sub_ne_zero.mpr hn),approx hf u v,gap_pos p,
    sq_nonneg (sin (π/(p:ℝ)))]

end
end Weyl
#print axioms Weyl.high_commute
