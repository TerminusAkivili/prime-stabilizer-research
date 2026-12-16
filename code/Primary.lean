/- Primary-component obstructions. All amplitudes are over the complex
   numbers. The last section is valid for arbitrary ambient dimensions. -/
import SecondDifference
open Finset
namespace Primary
noncomputable section

theorem incompatible_powers (p r : ℕ) (hp : p.Prime) (hr : 3 ≤ r)
    (a b : ℤ) :
    ¬ (p:ℤ)^r ∣ (p:ℤ)*p - (p:ℤ)^2*a*((p:ℤ)^2*b) := by
  intro h
  have d : (p:ℤ)^2*p ∣ (p:ℤ)^2*(1-(p:ℤ)^2*a*b) := by
    rw [show (p:ℤ)^2*(1-(p:ℤ)^2*a*b)=(p:ℤ)*p - (p:ℤ)^2*a*((p:ℤ)^2*b) by ring,
      ← pow_succ]
    exact dvd_trans (pow_dvd_pow _ hr) h
  have nz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have n := Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ nz) d
  have e : (p:ℤ) ∣ (p:ℤ)^2*a*b := ⟨p*a*b,by ring⟩
  have t := dvd_add n e
  rw [sub_add_cancel] at t
  exact hp.not_dvd_one (by exact_mod_cast t)

/-- The common corner is A. Along the two horizontal edges the
    p-th powers of the ratios disagree. Along both vertical ones
    they are one. -/
theorem rectangle {p : ℕ} (A B C D ω : ℂ)
    (nz : A ≠ 0) (root : ω ≠ 1)
    (ab : B^p=A^p) (cd : D^p=ω*C^p)
    (ac : C^p=A^p) (bd : D^p=B^p) : False := by
  rw [ac,bd,ab] at cd
  exact root (mul_right_cancel₀ (pow_ne_zero _ nz) (cd.symm.trans (one_mul _).symm))

theorem triangle (A B C : ℂ) (nz : A ≠ 0)
    (horizontal : B^4=A^4) (vertical : C^4=A^4)
    (diagonal : B^4= -C^4) : False := by
  rw [horizontal,vertical] at diagonal
  exact pow_ne_zero 4 nz (by linear_combination (norm := ring) diagonal / 2)

/-- Relative phase restrictions can be checked on any one nonzero
    coordinate after factoring out the other primary components. -/
theorem monomial_ratio {p : ℕ} {w a b c : ℂ}
    (nz : w ≠ 0) (eq : w*b=c*a) :
    b^p=(c^p/w^p)*a^p := by
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ nz),mul_comm,← mul_pow,← mul_pow,eq]

theorem qubit_conflict (a b : ℂ) (flat : ‖a‖=‖b‖)
    (plus : 1+a=0 ∨ ‖1+a‖=‖b‖)
    (minus : 1-a=0 ∨ ‖1-a‖=‖b‖) : False := by
  have e (z : ℂ) (f : ‖z‖=‖b‖) (h : 1+z=0 ∨ ‖1+z‖=‖b‖) : z.re < 0 := by
    rcases h with h|h
    · have v := congrArg Complex.re h
      simp at v
      linarith
    · have v := congrArg (fun t : ℝ => t^2) (h.trans f.symm)
      simp [Complex.sq_norm,Complex.normSq_apply] at v
      linarith
  have p := e a flat plus
  have q := e (-a) (by rw [norm_neg,flat]) (by simpa [sub_eq_add_neg] using minus)
  rw [Complex.neg_re] at q
  linarith

variable {p : ℕ} [Fact p.Prime]
variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- Translate a supported point to zero. Full affine span is expressed
    by the absence of a proper submodule containing the translate. -/
theorem lines (odd : (2:(ZMod p)) ≠ 0) (S : Set V) (z : 0 ∈ S)
    (span : ∀ L : Submodule (ZMod p) V, S ⊆ L → ∀ x, x ∈ L)
    (closed : ∀ x ∈ S, ∀ y ∈ S, ∀ t : (ZMod p), t • x+(1-t) • y ∈ S) :
    ∀ x, x ∈ S := by
  have sm (t : (ZMod p)) (x : V) (h : x ∈ S) : t • x ∈ S := by simpa using closed x h 0 z t
  have ad (x y : V) (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    have e := closed x hx y hy ((2:(ZMod p))⁻¹)
    rw [show 1-(2:(ZMod p))⁻¹ = (2:(ZMod p))⁻¹ by field_simp; ring,← smul_add] at e
    simpa only [smul_inv_smul₀ odd] using sm (2:(ZMod p)) _ e
  let L : Submodule (ZMod p) V :=
    { carrier := S, zero_mem' := z, smul_mem' := sm, add_mem' := ad _ _ }
  exact span L (fun _ h => h)

theorem planes {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (S : Set V) (z : 0 ∈ S)
    (span : ∀ L : Submodule (ZMod 2) V, S ⊆ L → ∀ x, x ∈ L)
    (closed : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, x+y+u ∈ S) : ∀ x, x ∈ S := by
  have sm (t : ZMod 2) (x : V) (h : x ∈ S) : t • x ∈ S := by
    rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) t with rfl | rfl
    · simpa using z
    · simpa using h
  have ad (x y : V) (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    simpa using closed x hx y hy 0 z
  let L : Submodule (ZMod 2) V :=
    { carrier := S, zero_mem' := z, smul_mem' := sm, add_mem' := ad _ _ }
  exact span L (fun _ h => h)

end
end Primary

