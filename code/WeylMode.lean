import WeylMass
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

open PauliLine
variable {u v : Label p X} {a : ℂ}

omit [Fintype X] in
theorem shift_scale (u : Label p X) (c : ℂ) (f : X → ℂ) :
    shift u (c • f) = c • shift u f := by
  funext x; simp [shift,mul_left_comm]

omit [Fintype X] in
theorem shift_sub (u : Label p X) (f g : X → ℂ) :
    shift u (f-g) = shift u f - shift u g := by
  funext x; simp [shift,mul_sub]

omit [Fintype X] in
theorem compose (u v : Label p X) (f : X → ℂ) :
    shift u (shift v f) = χ (v.2 u.1) • shift (u+v) f := by
  funext x; simp [shift,AddChar.map_add_eq_mul,add_assoc]; ring

omit [Fintype X] in
theorem swap (u v : Label p X) (f : X → ℂ) :
    shift u (shift v f) = χ (v.2 u.1 - u.2 v.1) • shift v (shift u f) := by
  rw [compose,compose v u,add_comm v,smul_smul,← AddChar.map_add_eq_mul,sub_add_cancel]

omit [Fintype X] in
theorem eigen_iff (u : Label p X) (a : ℂ) (f : X → ℂ) :
    shift u f = a • f ↔ Mode f u.1 (-u.2) a := by
  constructor
  · intro e x
    have t := congrFun e x
    simp only [shift,Pi.smul_apply,smul_eq_mul] at t
    apply mul_left_cancel₀ (PrimeFourier.char_ne χ (u.2 x))
    rw [t,LinearMap.neg_apply,← mul_assoc,mul_left_comm (χ _),← AddChar.map_add_eq_mul]
    simp
  intro e
  funext x
  simp only [shift,e x,LinearMap.neg_apply,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc,mul_left_comm (χ _),← AddChar.map_add_eq_mul]
  simp

omit [Fintype X] in
theorem joint_iff : Joint p f g ↔ ∀ (u : Label p X) (a : ℂ), a ≠ 0 →
    shift u f = a • f → shift u g = a • g := by
  constructor
  · intro h u a hn he
    exact (eigen_iff ..).mpr (h _ _ _ hn ((eigen_iff ..).mp he))
  intro h x l c hc e
  have he : shift (x,-l) f = c • f := (eigen_iff ..).mpr (by simpa using e)
  simpa using (eigen_iff ..).mp (h _ _ hc he)

theorem eigen_unit (hn : f ≠ 0) (e : shift u f = a • f) : ‖a‖^2 = 1 := by
  have h := shift_mass u f
  rw [e,mass_scale] at h
  exact mul_right_cancel₀ (mt (mass_zero _).mp hn) (h.trans (one_mul _).symm)

/-- Matrix elements between two vectors on which the same Pauli
acts by the same scalar vanish outside its commutant. -/
theorem commutes (hf : f ≠ 0) (h : shift u f = a • f) (t : shift u g = a • g)
    (nz : bracket f (shift v g) ≠ 0) : v.2 u.1 = u.2 v.1 := by
  have e := shift_bracket u f (shift v g)
  rw [h,swap,t,shift_scale,bracket_scale_left,bracket_scale,bracket_scale] at e
  have k : conj a * a = 1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,eigen_unit hf h,Complex.ofReal_one]
  rw [mul_left_comm,← mul_assoc (conj a),k,one_mul] at e
  have ne := mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  exact sub_eq_zero.mp (ZMod.injective_stdAddChar (ne.trans (AddChar.map_zero_eq_one _).symm))

theorem ray_energy (ray : Ray p f) (hf : mass f=1) (v : Label p X) :
    energy f v = 0 ∨ energy f v = 1 := by
  by_cases he : coeff f v = 0
  · left; simp [energy,he]
  have joint : Joint p f (shift v f) := by
    rw [joint_iff]
    intro u a _ h
    rw [swap,commutes ray.1 h h he,sub_self,AddChar.map_zero_eq_one,one_smul,h,shift_scale]
  obtain ⟨b,hb⟩ := ray.2 _ joint
  right
  simp [energy,coeff,hb,bracket_scale,bracket_self,hf,eigen_unit ray.1 hb]

theorem ray_alpha (ray : Ray p f) (hf : mass f=1) : alpha p f=1 := by
  rw [alpha,div_eq_iff (by positivity),one_mul,← total hf p]
  exact sum_congr rfl (fun u _ => by rcases ray_energy ray hf u with h|h <;> simp [h])

end
end Weyl
#print axioms Weyl.ray_alpha
