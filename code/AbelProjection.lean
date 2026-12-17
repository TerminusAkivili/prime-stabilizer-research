import AbelProject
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

def offset (H : AddSubgroup (Label X)) : Label X →+ Dual H where
  toFun v := (skew v).compAddMonoidHom H.subtype
  map_zero' := by ext x : 1; exact skew_zero _
  map_add' := by intro u v; ext x : 1; exact skew_hom _ _ _

omit [Fintype X] in
theorem zero_offset (v : Label X) : offset H v = 0 ↔ v ∈ perp H := by
  rw [AddChar.eq_zero_iff,mem_perp]
  simp [offset]

namespace Lift
variable (l : Lift H) (w : Dual H) (f g : X → ℂ)

theorem moves (v : Label X) :
    l.proj w (shift v f) = shift v (l.proj (w-offset H v) f) := by
  rw [l.on_vec,l.on_vec,shift_scale,shift_sum]
  congr 1
  refine sum_congr rfl (fun u _ => ?_)
  rw [shift_scale,swap _ v,smul_smul,skew_swap]
  congr 1
  rw [phase,phase,inv_div,inv_div,AddChar.sub_apply]
  change w u / l.c u * skew v (-u.val) = (w u * skew v (-u.val)) / l.c u
  ring

theorem commutes {v : Label X} (hv : v ∈ perp H) :
    l.proj w (shift v f) = shift v (l.proj w f) := by
  rw [l.moves,(zero_offset _).mpr hv,sub_zero]

theorem labels (hn : l.proj w f ≠ 0) :
    (modes f ⊓ perp H) ⊔ H ≤ modes (l.proj w f) := by
  refine sup_le ?_ ?_
  · rintro v ⟨⟨a,ha,t⟩,hv⟩
    exact ⟨a,ha,by rw [← l.commutes w f hv,t,map_smul]⟩
  · intro u hu
    exact eigen_mem hn (l.eigen w f ⟨u,hu⟩)

theorem preserve (h : Ray f) (hn : l.proj w f ≠ 0) : Ray (l.proj w f) := by
  have iso : H ≤ perp H := by
    have e : H ≤ modes (l.proj w f) := le_sup_right.trans (l.labels w f hn)
    exact e.trans ((isotropic hn).trans (rev e))
  exact ray_of_lagrangian hn (update h.self_dual iso) (l.labels w f hn)

theorem fixes (h : ∀ u : H, shift u f = l.phase w u • f) : l.proj w f = f := by
  rw [l.on_vec]
  simp only [h,inv_smul_smul₀ (l.phase_ne w _),sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

theorem idem : l.proj w (l.proj w f) = l.proj w f :=
  l.fixes w _ (l.eigen w _)

theorem on_left :
    bracket f (l.proj w g) = bracket (l.proj w f) (l.proj w g) := by
  rw [← bracket_symm,l.adjoint,bracket_symm]

theorem spectral_weight :
    bracket f (l.proj w f) = (mass (l.proj w f):ℂ) := by
  rw [l.on_left,bracket_self]

theorem overlap (he : ∀ u : H, shift u f = l.phase w u • f) :
    bracket f g = bracket f (l.proj w g) := by
  rw [← l.fixes w f he]
  exact l.adjoint w f g

theorem same_mass {v : Label X} (hv : v ∈ modes f) :
    mass (l.proj (w-offset H v) f) = mass (l.proj w f) := by
  obtain ⟨a,_,e⟩ := hv
  by_cases hn : f=0
  · simp [hn]
  rw [← shift_mass v,l.moves w f v |>.symm,e,map_smul,mass_scale,eigen_unit hn e,one_mul]

theorem piece (h : perp H=H) (hn : l.proj w f ≠ 0) :
    ∃ a : ℂ, l.proj w g = a • l.proj w f := by
  apply one_line h hn (le_sup_right.trans (l.labels _ _ hn))
  intro u hu a he
  have eq := scalar_unique hn ((l.eigen w f ⟨u,hu⟩).symm.trans he)
  rw [← eq]
  exact l.eigen w g ⟨u,hu⟩

theorem shift_edge {w z : Dual H} (h : Ray f)
    (hu : l.proj w f ≠ 0) (hv : l.proj z f ≠ 0) :
    ∃ v ∈ modes f, z - offset H v = w := by
  obtain ⟨q,t⟩ := lift_of_vec h.1 (le_refl (modes f))
  have hf : ∀ u : modes f, shift u f = q.phase 0 u • f := by simpa [phase] using t
  have hit (a : Dual H) (ha : l.proj a f ≠ 0) : q.proj 0 (l.proj a f) ≠ 0 := by
    intro e
    have k := q.overlap 0 f (l.proj a f) hf
    rw [e,l.spectral_weight,show bracket f 0 = 0 by simp [bracket],Complex.ofReal_eq_zero] at k
    exact ha ((mass_zero _).mp k)
  have hq := hit w hu
  obtain ⟨a,e⟩ := q.piece 0 f (l.proj w f) h.self_dual (by rw [q.fixes _ _ hf]; exact h.1)
  rw [q.fixes _ _ hf] at e
  have nz : a ≠ 0 := by intro k; rw [k,zero_smul] at e; exact hq e
  by_contra! no
  have ez : bracket (l.proj z f) (q.proj 0 (l.proj w f)) = 0 := by
    have y (v : modes f) : bracket (l.proj z f) (shift v (l.proj w f)) = 0 := by
      rw [← l.idem z f,l.adjoint,l.idem,l.moves]
      have bad : l.proj (z-offset H v) (l.proj w f) = 0 := by
        apply (mass_zero _).mp
        apply Complex.ofReal_injective
        rw [← l.spectral_weight,Complex.ofReal_zero]
        exact l.disjoint f _ (Ne.symm (no v v.property))
      rw [bad,show shift v (0 : X → ℂ)=0 from (op v.val).map_zero]
      simp [bracket]
    rw [q.on_vec,bracket_scale]
    have s (x : X → ℂ) (T : modes f → X → ℂ) :
        bracket x (∑ v, T v) = ∑ v, bracket x (T v) := by
      simp only [bracket,sum_apply,mul_sum]
      rw [sum_comm]
    rw [s]
    simp only [bracket_scale,y,mul_zero,sum_const_zero]
  rw [e,bracket_scale,l.adjoint,bracket_self] at ez
  exact hv ((mass_zero _).mp (by exact_mod_cast (mul_eq_zero.mp ez).resolve_left nz))

end Lift
end
end AbelPauli
#print axioms AbelPauli.Lift.preserve
#print axioms AbelPauli.Lift.shift_edge
