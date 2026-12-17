import AbelDual
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {u v : Label X} {a : ℂ}
omit [Fintype X] in
theorem shift_scale (u : Label X) (c : ℂ) (f : X → ℂ) :
    shift u (c • f) = c • shift u f := by
  funext x; simp [shift,mul_left_comm]

omit [Fintype X] in
theorem shift_sub (u : Label X) (f g : X → ℂ) :
    shift u (f-g) = shift u f - shift u g := by
  funext x; simp [shift,mul_sub]

omit [Fintype X] in
theorem compose (u v : Label X) (f : X → ℂ) :
    shift u (shift v f) = (v.2 u.1) • shift (u+v) f := by
  funext x; simp [shift,AddChar.map_add_eq_mul,add_assoc]; ring


omit [Fintype X] in
@[simp] theorem shift_zero (f : X → ℂ) : shift 0 f = f := by ext x : 1; simp [shift]

omit [Fintype X] in
theorem swap (u v : Label X) (f : X → ℂ) :
    shift u (shift v f) = skew u v • shift v (shift u f) := by
  rw [compose,compose v u,add_comm v,smul_smul]
  change _ = (v.2 u.1 * u.2 (-v.1) * u.2 v.1) • _
  rw [mul_assoc,back,mul_one]

theorem eigen_unit (hn : f ≠ 0) (e : shift u f = a • f) : ‖a‖^2 = 1 := by
  have h := shift_mass u f
  rw [e,mass_scale] at h
  exact mul_right_cancel₀ (mt (mass_zero _).mp hn) (h.trans (one_mul _).symm)

/-- Matrix elements between two vectors on which the same Pauli
acts by the same scalar vanish outside its commutant. -/
theorem commutes (hf : f ≠ 0) (h : shift u f = a • f) (t : shift u g = a • g)
    (nz : bracket f (shift v g) ≠ 0) : skew u v = 1 := by
  have e := shift_bracket u f (shift v g)
  rw [h,swap,t,shift_scale,bracket_scale_left,bracket_scale,bracket_scale] at e
  have k : conj a * a = 1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,eigen_unit hf h,Complex.ofReal_one]
  rw [mul_left_comm,← mul_assoc (conj a),k,one_mul] at e
  have ne := mul_right_cancel₀ nz (e.trans (one_mul _).symm)
  exact ne


def modes (f : X → ℂ) : AddSubgroup (Label X) where
  carrier := {u | ∃ a : ℂ, a ≠ 0 ∧ shift u f = a • f}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' {u v} hu hv := by
    obtain ⟨a,ha,e⟩ := hu
    obtain ⟨b,hb,t⟩ := hv
    refine ⟨(v.2 u.1)⁻¹*(b*a),mul_ne_zero (inv_ne_zero (dne _ _)) (mul_ne_zero hb ha),?_⟩
    rw [mul_smul,mul_smul,← e,← shift_scale,← t,compose,inv_smul_smul₀ (dne _ _)]
  neg_mem' {u} hu := by
    obtain ⟨a,ha,e⟩ := hu
    refine ⟨a⁻¹ * (u.2 (-u.1)), mul_ne_zero (inv_ne_zero ha) (dne _ _),?_⟩
    have h := compose (-u) u f
    rw [e,shift_scale,neg_add_cancel,shift_zero] at h
    rw [mul_smul,show (u.2 (-u.1)) • f = a • shift (-u) f from h.symm,
      inv_smul_smul₀ ha]

def Ray (f : X → ℂ) := f ≠ 0 ∧ perp (modes f) ≤ modes f

theorem eigen_mem (hn : f ≠ 0) (e : shift u f = a • f) : u ∈ modes f :=
  ⟨a,fun h => by have k := eigen_unit hn e; simp [h] at k,e⟩

theorem commuting (hn : f ≠ 0) (hu : u ∈ modes f) (hv : v ∈ modes f) : skew u v=1 := by
  obtain ⟨_,_,e⟩ := hu
  obtain ⟨b,hb,t⟩ := hv
  apply commutes hn e e
  rw [t,bracket_scale,bracket_self]
  exact mul_ne_zero hb (by exact_mod_cast (mt (mass_zero _).mp hn))

theorem isotropic (hn : f ≠ 0) : modes f ≤ perp (modes f) :=
  fun _ a _ b => commuting hn b a

theorem Ray.self_dual (h : Ray f) : perp (modes f) = modes f :=
  le_antisymm h.2 (isotropic h.1)

theorem Ray.size (h : Ray f) : Fintype.card (modes f) = Fintype.card X := by
  have k := perp_size (modes f)
  rw [h.self_dual,← sq] at k
  exact Nat.pow_left_injective (by decide : 2≠0) k

theorem ray_of_size (hn : f ≠ 0) (hs : Fintype.card X ≤ Fintype.card (modes f)) : Ray f := by
  have h : Fintype.card (perp (modes f)) ≤ Fintype.card (modes f) := by
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=modes f))
    rw [perp_size,← sq]
    exact Nat.pow_le_pow_left hs _
  refine ⟨hn,le_of_eq (AddSubgroup.eq_of_le_of_card_ge (isotropic hn) ?_).symm⟩
  simpa only [Nat.card_eq_fintype_card] using h

theorem mode_energy (hf : mass f=1) (hv : v ∈ modes f) : energy f v = 1 := by
  obtain ⟨a,_,e⟩ := hv
  rw [energy,coeff,e,bracket_scale,bracket_self,hf,Complex.ofReal_one,mul_one]
  exact eigen_unit (fun h => by rw [(mass_zero _).mpr h] at hf; exact zero_ne_one hf) e

theorem Ray.off (h : Ray f) (hv : v ∉ modes f) : coeff f v = 0 := by
  by_contra e
  refine hv (h.2 ?_)
  intro u hu
  obtain ⟨_,_,t⟩ := hu
  exact commutes h.1 t t e

end
end AbelPauli
#print axioms AbelPauli.Ray.size
#print axioms AbelPauli.ray_of_size
#print axioms AbelPauli.Ray.off
