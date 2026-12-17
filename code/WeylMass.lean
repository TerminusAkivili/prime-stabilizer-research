import FidelityExtract

/- Orthogonality on finite prime-field modules. The shift has sign
chosen for pullback on amplitudes. The omitted Weyl phase has modulus
one and is reinstated when forming commuting projectors. -/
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

abbrev Label (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X] :=
  X × Dual p X

theorem dual_card (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module (ZMod p) X]
    [Fintype X] : Fintype.card (Dual p X) = Fintype.card X :=
  Fintype.card_congr (Module.finBasis (ZMod p) X).toDualEquiv.symm.toEquiv

variable {u v : Label p X}

def shift (u : Label p X) (f : X → ℂ) (x : X) := χ (u.2 x)*f (x+u.1)
def coeff (f : X → ℂ) (u : Label p X) := bracket f (shift u f)
def energy (f : X → ℂ) (u : Label p X) := ‖coeff f u‖^2
variable (p) in
def alpha (f : X → ℂ) := (∑ u : Label p X, energy f u ^ 2) / (Fintype.card X:ℝ)

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem bracket_self (f : X → ℂ) : bracket f f = (mass f : ℂ) := by
  simp [bracket,mass,Complex.conj_mul']

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem bracket_symm (f g : X → ℂ) : conj (bracket f g) = bracket g f := by
  simp [bracket,mul_comm]

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem bracket_scale (f g : X → ℂ) (c : ℂ) : bracket f (c • g) = c * bracket f g := by
  simp [bracket,mul_sum,mul_left_comm]

omit [Module (ZMod p) X] [AddCommGroup X] in
theorem bracket_scale_left (f g : X → ℂ) (c : ℂ) :
    bracket (c • f) g = conj c * bracket f g := by
  rw [← bracket_symm,bracket_scale,map_mul,bracket_symm]

theorem transform (p : ℕ) [Fact p.Prime] {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Fintype X] (f : X → ℂ) :
    (∑ l : Dual p X, ‖∑ x, ZMod.stdAddChar (l x)*f x‖^2) =
      (Fintype.card X:ℝ) * mass f := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul',map_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  let t (l : Dual p X) (s : X × X) := ψ (l (s.2-s.1)) * (conj (f s.1)*f s.2)
  calc
    _ = ∑ l, ∑ s, t l s := by
      refine sum_congr rfl (fun l _ => ?_)
      rw [sum_mul_sum,Fintype.sum_prod_type]
      refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
      unfold t ψ
      rw [← phase_diff,map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [t,ψ,← Finset.sum_mul,Gauss.dualDelta,dual_card,sub_eq_zero,
        Fintype.sum_prod_type]
      simp [mass,ite_mul,Complex.conj_mul',mul_sum]

theorem shift_mass (u : Label p X) (f : X → ℂ) : mass (shift u f) = mass f := by
  simp only [mass,shift,norm_mul,AddChar.norm_apply,one_mul]
  exact Equiv.sum_comp (Equiv.addRight _) (fun x => ‖f x‖^2)

theorem shift_bracket (u : Label p X) (f g : X → ℂ) :
    bracket (shift u f) (shift u g) = bracket f g := by
  apply Fintype.sum_equiv (Equiv.addRight u.1)
  intro x
  simp only [shift,map_mul,Equiv.coe_addRight]
  rw [mul_mul_mul_comm,Complex.conj_mul',AddChar.norm_apply]
  simp

theorem parseval (p : ℕ) [Fact p.Prime] {X : Type} [AddCommGroup X]
    [Module (ZMod p) X] [Fintype X] (f g : X → ℂ) :
    (∑ u : Label p X, ‖bracket f (shift u g)‖^2) =
      Fintype.card X * (mass f * mass g) := by
  have e (a : X) : (∑ l : Dual p X, ‖bracket f (shift (a,l) g)‖^2) =
      Fintype.card X * (∑ x, ‖f x‖^2 * ‖g (x+a)‖^2) := by
    simpa [bracket,shift,mass,mul_left_comm,mul_pow] using
      transform p (fun x => conj (f x)*g (x+a))
  rw [Fintype.sum_prod_type]
  simp only [e,← mul_sum]
  congr 1
  rw [sum_comm]
  have h (x : X) : ∑ a, ‖g (x+a)‖^2 = mass g :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖g y‖^2)
  simp only [← Finset.mul_sum,h,← Finset.sum_mul]
  rfl

theorem total (hf : mass f=1) (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] :
    (∑ u : Label p X, energy f u) = Fintype.card X := by
  simpa only [hf,one_mul,mul_one] using parseval p f f

theorem energy_le (hf : mass f=1) (u : Label p X) : energy f u ≤ 1 := by
  have t := cauchy f (shift u f)
  rwa [shift_mass,hf,one_mul] at t

theorem alpha_nn (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (f : X → ℂ) :
    0 ≤ alpha p f := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

variable (p) in
theorem alpha_le (hf : mass f=1) : alpha p f ≤ 1 := by
  rw [alpha,div_le_iff₀ (by positivity),one_mul,← total hf p]
  exact sum_le_sum (fun u _ => pow_two (energy f u) ▸
    mul_le_of_le_one_right (sq_nonneg _) (energy_le hf u))

theorem alpha_scale (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (f : X → ℂ) (c : ℂ) :
    alpha p (c • f) = (‖c‖^2)^4 * alpha p f := by
  have e (u : Label p X) : shift u (c • f) = c • shift u f := by
    funext x
    simp [shift,mul_left_comm]
  simp only [alpha,energy,coeff,e,bracket_scale_left,bracket_scale,norm_mul,
    RCLike.norm_conj,mul_div_assoc',Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

end
end Weyl
#print axioms Weyl.parseval
#print axioms Weyl.alpha_le
