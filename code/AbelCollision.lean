import AbelProjection
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

variable {H : AddSubgroup (Label X)}
theorem self_size (h : perp H = H) : Fintype.card H = Fintype.card X := by
  have k := perp_size H
  rw [h,← sq] at k
  exact Nat.pow_left_injective (by decide : 2≠0) k

theorem sum_over (H : AddSubgroup (Label X)) (a : Label X → ℝ) :
    (∑ v, if v∈H then a v else 0) = ∑ v : H, a v := by
  rw [← sum_filter]
  exact sum_subtype _ (fun u => by simp) a

theorem smaller (H : AddSubgroup (Label X)) (a : Label X → ℝ) (ha : ∀ v, 0 ≤ a v) :
    (∑ v : H, a v) ≤ ∑ v, a v := by
  rw [← sum_over]
  refine sum_le_sum (fun i _ => ?_)
  split <;> [exact le_rfl; exact ha i]

namespace Lift
variable (l : Lift H) (f : X → ℂ)

theorem root (w : Dual H) :
    (Fintype.card H:ℂ)*mass (l.proj w f) =
    ∑ u : H, w u *((l.c u)⁻¹ * coeff f u) := by
  rw [← l.spectral_weight,bracket]
  simp only [l.on_point,coeff,bracket,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun x _ => ?_))
  have hn : (Fintype.card H:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The collision probability of the whole outcome law. -/
theorem collision :
    (Fintype.card H:ℝ) * ∑ w, mass (l.proj w f)^2 = ∑ u : H, energy f u := by
  have t := transform (fun u : H => (l.c u)⁻¹ * coeff f u)
  have e : mass (fun u : H => (l.c u)⁻¹ * coeff f u) = ∑ u : H, energy f u := by
    simp only [mass,norm_mul,mul_pow,norm_inv,inv_pow,l.unit,inv_one,one_mul,energy]
  rw [e] at t
  simp only [← l.root f,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,← mul_sum,sq (Fintype.card H:ℝ),mul_assoc] at t
  exact mul_left_cancel₀ (by positivity : (Fintype.card H:ℝ) ≠ 0) t

theorem flat (hf : Ray f) {w z : Dual H} (hw : l.proj w f ≠ 0) (hz : l.proj z f ≠ 0) :
    mass (l.proj w f) = mass (l.proj z f) := by
  obtain ⟨v,hv,e⟩ := l.shift_edge f hf hw hz
  rw [← e]
  exact l.same_mass _ f hv

theorem affine (hf : Ray f) {w z y : Dual H} (hw : l.proj w f ≠ 0)
    (hz : l.proj z f ≠ 0) (hy : l.proj y f ≠ 0) :
    l.proj (w-z+y) f ≠ 0 := by
  obtain ⟨v,hv,e⟩ := l.shift_edge f hf hw hz
  rw [← e,show z-offset H v-z+y = y-offset H v by abel]
  exact mt (mass_zero _).mpr (by rw [l.same_mass _ f hv]; exact mt (mass_zero _).mp hy)

theorem partition (hn : f ≠ 0) (h : H ≤ modes f) :
    ∃ w, l.proj w f = f := by
  obtain ⟨w,hw⟩ : ∃ w, l.proj w f ≠ 0 := by
    by_contra! no
    exact hn (by rw [← l.recovers f]; simp [no])
  refine ⟨w,l.fixes w f ?_⟩
  intro u
  obtain ⟨a,ha,t⟩ : ∃ a : ℂ, a≠0 ∧ shift u f = a • f := h u.property
  have p : u.val ∈ perp H := fun v hv => commuting hn (h hv) (h u.property)
  have e := l.commutes w f p
  rw [l.eigen,t,map_smul] at e
  rw [← scalar_unique hw e]
  exact t

theorem on_ray (h : perp H=H) (hg : Ray g) (he : H ≤ modes g) (hu : mass g=1) :
    ∃ w, ‖bracket f g‖^2 = mass (l.proj w f) := by
  obtain ⟨w,hw⟩ := l.partition g hg.1 he
  obtain ⟨a,e⟩ := l.piece w g f h (by rw [hw]; exact hg.1)
  refine ⟨w,?_⟩
  rw [hw] at e
  have k := l.on_left w f g
  rw [hw,e] at k
  rw [k,e,bracket_scale_left,bracket_self,hu,mass_scale,hu,mul_one,Complex.ofReal_one,
    mul_one,RCLike.norm_conj]

end Lift
end
end AbelPauli
#print axioms AbelPauli.Lift.collision
#print axioms AbelPauli.Lift.affine
#print axioms AbelPauli.Lift.on_ray
