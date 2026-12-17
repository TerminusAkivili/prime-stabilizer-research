import AbelBest
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

open Weyl (diff_bound residual)
open Real
variable {p : ℕ} [NeZero p]
local notation "F" => ZMod p
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

theorem root_index {a : ℂ} (h : a^p = 1) : ∃ z : F, χ z = a := by
  have pr : IsPrimitiveRoot (χ 1) p := by
    constructor
    · rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,
        AddChar.map_zero_eq_one]
    · intro n e
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one] at e
      exact (CharP.cast_eq_zero_iff F p n).mp
        (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
  obtain ⟨n,_,e⟩ := pr.eq_pow_of_pow_eq_one h
  exact ⟨n • (1:F),by rw [AddChar.map_nsmul_eq_pow,e]⟩

def gap (p : ℕ) : ℝ := sin (π/p)^2/16

theorem gap_pos {p : ℕ} (hp₀ : 2 ≤ p) : 0 < gap p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from hp₀)
  have hs : 0 < sin (π/p) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos h)
  unfold gap
  positivity

theorem phase_sep (hp₀ : 2 ≤ p) {z : F} (h : z ≠ 0) :
    4*sin (π/p)^2 ≤ ‖χ z - 1‖^2 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast hp₀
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

theorem approx (hf : mass f=1) (u v : Label X) :
    mass (shift u (shift v f) - (coeff f v * coeff f u) • f) ≤
      2*((1-energy f v)+(1-energy f u)) := by
  have h : shift u (shift v f) - (coeff f v * coeff f u) • f =
      shift u (shift v f - coeff f v • f) - (-coeff f v) • (shift u f - coeff f u • f) := by
    rw [shift_sub,shift_scale,neg_smul,smul_sub,smul_smul]; abel
  rw [h]
  apply (diff_bound _ _).trans
  rw [shift_mass,mass_scale,norm_neg]
  have e (w : Label X) : mass (shift w f - coeff f w • f)=1-energy f w := by
    rw [coeff,residual hf,shift_mass,hf]; rfl
  rw [e,e]
  have t : ‖coeff f v‖^2 ≤ 1 := energy_le hf v
  gcongr
  exact mul_le_of_le_one_left (sub_nonneg.mpr (energy_le hf u)) t

theorem high_commute (hp : 2 ≤ p) (bound : ∀ x : X, p • x=0) (hf : mass f=1) {u v : Label X}
    (hu : 1-gap p < energy f u) (hv : 1-gap p < energy f v) :
    skew u v = 1 := by
  by_contra hn
  let d := (coeff f v * coeff f u) • f
  have k := diff_bound (shift u (shift v f)-d) (shift v (shift u f)-d)
  rw [sub_sub_sub_cancel_right] at k
  have e : mass (shift u (shift v f)-shift v (shift u f)) = ‖skew u v-1‖^2 := by
    have r (c : ℂ) (g : X → ℂ) : c • g - g = (c-1) • g := by rw [sub_smul,one_smul]
    rw [swap,r,mass_scale,shift_mass,shift_mass,hf,mul_one]
  rw [e] at k
  have s := approx hf v u
  rw [mul_comm (coeff f u)] at s
  unfold d at k
  unfold gap at hu hv
  have e0 : skew u v ^ p = 1 := by
    change (v.2 u.1 * u.2 (-v.1)) ^ p = _
    rw [mul_pow,← AddChar.map_nsmul_eq_pow,← AddChar.map_nsmul_eq_pow,bound,bound]
    simp
  obtain ⟨z,hz⟩ := root_index e0
  have hnz : z≠0 := by intro k; rw [k] at hz; simp [← hz] at hn
  have se := phase_sep hp hnz
  rw [hz] at se
  linarith [se,approx hf u v,gap_pos hp,
    sq_nonneg (sin (π/(p:ℝ)))]

theorem compare (hp : 2 ≤ p) (bound : ∀ x : X, p • x=0) (hf : mass f=1) :
    gap p * dist f ≤ 1 - alpha f := by
  let T := {u : Label X | 1-gap p < energy f u}
  obtain ⟨H,he,hm⟩ := lagrangian (closure_iso (T:=T)
    (fun _ hu _ hv => high_commute hp bound hf hu hv))
  have hs (u : Label X) (h : 1-gap p < energy f u) : u ∈ H := he (AddSubgroup.subset_closure h)
  obtain ⟨l⟩ := has_lift (le_of_eq hm.symm)
  have hw := l.bound hm hf
  have e (v : Label X) :
      gap p * (energy f v - (if v∈H then energy f v else 0)) ≤
        energy f v - (energy f v)^2 := by
    have hp : 0 ≤ energy f v := sq_nonneg _
    split
    · nlinarith [energy_le hf v]
    · next hv =>
        have t := not_lt.mp (mt (hs v) hv)
        nlinarith
  have t := sum_le_sum (s:=univ) (fun i _ => e i)
  rw [← Finset.mul_sum,sum_sub_distrib,sum_over,total hf,
    sum_sub_distrib,total hf] at t
  have d : 0 < (Fintype.card X:ℝ) := by positivity
  rw [alpha,dist,le_sub_comm,div_le_iff₀ d]
  linarith [mul_le_mul_of_nonneg_left hw (gap_pos hp).le]


end
end AbelPauli
#print axioms AbelPauli.high_commute
#print axioms AbelPauli.compare
