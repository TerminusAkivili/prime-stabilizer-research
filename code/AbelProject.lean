import AbelLift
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
namespace Lift
variable (l : Lift H) (w : Dual H) (f g : X → ℂ)

def phase (u : H) := l.c u / w u

omit [Fintype X] in
theorem c_ne (u : H) : l.c u ≠ 0 := by
  intro e
  have t := l.unit u
  simp [e] at t

theorem phase_ne (u : H) : l.phase w u ≠ 0 := div_ne_zero (l.c_ne u) (dne _ _)

theorem phase_unit (u : H) : ‖l.phase w u‖^2 = 1 := by
  rw [phase,norm_div,AddChar.norm_apply,div_one,l.unit]

omit [Fintype X] in
theorem mult (u v : H) :
    l.phase w u * l.phase w v = v.val.2 u.val.1 * l.phase w (u+v) := by
  rw [phase,phase,phase,div_mul_div_comm,l.product,AddChar.map_add_eq_mul,mul_div_assoc]

def proj : Module.End ℂ (X → ℂ) :=
  (Fintype.card H:ℂ)⁻¹ • ∑ u : H, (l.phase w u)⁻¹ • op u

theorem on_vec : l.proj w f =
    (Fintype.card H:ℂ)⁻¹ • ∑ u : H, (l.phase w u)⁻¹ • shift u f := by
  simp only [proj,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem on_point (x : X) :
    l.proj w f x = (Fintype.card H:ℂ)⁻¹ * ∑ u : H, w u * ((l.c u)⁻¹ * shift u f x) := by
  simp only [on_vec,Pi.smul_apply,smul_eq_mul,sum_apply,phase,inv_div]
  simp only [div_eq_mul_inv,mul_assoc]

theorem eigen (v : H) :
    shift v (l.proj w f) = l.phase w v • l.proj w f := by
  rw [on_vec,shift_scale,shift_sum,smul_comm (l.phase w v)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft v)
  intro u
  simp only [Equiv.coe_addLeft,shift_scale,compose,smul_smul,AddSubgroup.coe_add]
  congr 1
  have hu := l.phase_ne w u
  have hv := l.phase_ne w (v+u)
  have t := l.mult w v u
  rw [mul_comm (l.phase w v)] at t
  field_simp
  exact t.symm

theorem recovers : ∑ w : Dual H, l.proj w f = f := by
  funext x
  simp only [sum_apply,on_point,← Finset.mul_sum]
  rw [sum_comm]
  simp only [← Finset.sum_mul,AddChar.sum_apply_eq_ite,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,AddSubgroup.coe_zero,l.zero,inv_one,one_mul,shift_zero]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Fintype.card_ne_zero (α:=H))) _

theorem disjoint {w z : Dual H} (h : w ≠ z) :
    bracket (l.proj w f) (l.proj z g) = 0 := by
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp h
  have t := shift_bracket u.val (l.proj w f) (l.proj z g)
  rw [l.eigen,l.eigen,bracket_scale_left,bracket_scale,← mul_assoc] at t
  by_contra hn
  have s := mul_right_cancel₀ hn (t.trans (one_mul _).symm)
  have q : conj (l.phase w u)*l.phase w u = 1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,l.phase_unit,Complex.ofReal_one]
  have k : l.phase z u=l.phase w u :=
    mul_left_cancel₀ (by simp [l.phase_ne]) (s.trans q.symm)
  exact hu (mul_left_cancel₀ (l.c_ne u)
    ((div_eq_div_iff (dne z u) (dne w u)).mp k))

theorem adjoint :
    bracket (l.proj w f) g = bracket (l.proj w f) (l.proj w g) := by
  conv_lhs => rhs; rw [← l.recovers g]
  have h (v : X → ℂ) (a : Dual H → X → ℂ) :
      bracket v (∑ z, a z) = ∑ z, bracket v (a z) := by
    simp only [bracket,sum_apply,Finset.mul_sum]
    rw [sum_comm]
  rw [h]
  exact sum_eq_single w (fun z _ hz => l.disjoint f g (Ne.symm hz)) (by simp)

theorem complete :
    (∑ z, bracket (l.proj z f) (l.proj z g)) = bracket f g := by
  simp only [← l.adjoint]
  conv_rhs => lhs; rw [← l.recovers f]
  simp only [bracket,sum_apply,map_sum,Finset.sum_mul]
  rw [sum_comm]

theorem total : (∑ z, mass (l.proj z f)) = mass f := by
  have h := l.complete f f
  simp only [bracket_self,← Complex.ofReal_sum,Complex.ofReal_inj] at h
  exact h

end Lift
end
end AbelPauli
#print axioms AbelPauli.Lift.eigen
#print axioms AbelPauli.Lift.complete
#print axioms AbelPauli.Lift.total
