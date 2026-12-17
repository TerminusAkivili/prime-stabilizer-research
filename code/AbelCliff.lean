import AbelOutcome
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

structure Clifford (X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] where
  map : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ)
  lab : Label X ≃+ Label Y
  gram : ∀ f g, bracket (map f) (map g) = bracket f g
  act : ∀ v, ∃ c : ℂ, c ≠ 0 ∧ ∀ f, shift (lab v) (map f) = c • map (shift v f)

namespace Clifford
variable (T : Clifford X Y)
def symm : Clifford Y X where
  map := T.map.symm
  lab := T.lab.symm
  gram f g := by simpa using (T.gram (T.map.symm f) (T.map.symm g)).symm
  act v := by
    obtain ⟨c,hc,t⟩ := T.act (T.lab.symm v)
    refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
    intro f
    apply T.map.injective
    have h := t (T.map.symm f)
    rw [T.map.apply_symm_apply,T.lab.apply_symm_apply] at h
    rw [map_smul,T.map.apply_symm_apply,h,inv_smul_smul₀ hc]

def trans (S : Clifford Y Z) : Clifford X Z where
  map := T.map.trans S.map
  lab := T.lab.trans S.lab
  gram f g := (S.gram _ _).trans (T.gram _ _)
  act v := by
    obtain ⟨c,hc,t⟩ := T.act v
    obtain ⟨d,hd,s⟩ := S.act (T.lab v)
    refine ⟨d*c,mul_ne_zero hd hc,fun f => ?_⟩
    simp only [AddEquiv.trans_apply,LinearEquiv.trans_apply,s,t,map_smul,mul_smul]

theorem ne (hf : f ≠ 0) : T.map f ≠ 0 := by simpa using hf

theorem mass_eq (f : X → ℂ) : mass (T.map f) = mass f := by
  rw [mass_re,T.gram,← mass_re]

include T in
theorem size : Fintype.card X=Fintype.card Y := by
  have e := T.map.finrank_eq
  simpa only [Module.finrank_fintype_fun_eq_card] using e

theorem eigen {u : Label X} (h : u ∈ modes f) : T.lab u ∈ modes (T.map f) := by
  obtain ⟨c,hc,t⟩ := T.act u
  obtain ⟨a,ha,e⟩ := h
  exact ⟨c*a,mul_ne_zero hc ha,by rw [t,e,map_smul,mul_smul]⟩

theorem ray (h : Ray f) : Ray (T.map f) := by
  apply ray_of_size (T.ne h.1)
  rw [← T.size,← h.size]
  exact Fintype.card_le_of_injective (fun v : modes f => (⟨T.lab v,T.eigen v.property⟩:modes (T.map f)))
    (fun x y e => Subtype.ext (T.lab.injective (congrArg Subtype.val e)))

theorem ray_iff : Ray (T.map f) ↔ Ray f := by
  refine ⟨fun h => ?_,T.ray⟩
  simpa [symm] using T.symm.ray h

theorem outcome {u : Label X} (h : Outcome u f g) :
    Outcome (T.lab u) (T.map f) (T.map g) := by
  obtain ⟨c,hc,t⟩ := T.act u
  obtain ⟨a,e,k⟩ := h.orth
  refine ⟨T.ne h.nz,c*a,by rw [t,e,map_smul,mul_smul],?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := T.map.surjective z
  rw [T.gram,T.gram]
  apply k
  rw [t,mul_smul,← map_smul T.map a] at hz
  exact T.map.injective (smul_right_injective _ hc hz)

theorem terminal (h : Terminal f) : Terminal (T.map f) := by
  apply terminal_of_outcome
  intro v hv g t
  have hg := h.outcome (u:=T.lab.symm v) (by rwa [T.lab.symm.addOrderOf_eq])
    (g:=T.map.symm g) (by simpa [symm] using T.symm.outcome t)
  simpa using T.ray hg

theorem critical (h : Critical f) : Critical (T.map f) := by
  refine ⟨T.ne h.nonzero,T.terminal h.test,?_⟩
  intro v hv
  have e := h.free (T.lab.symm v) (by simpa [symm] using T.symm.eigen hv)
  exact T.lab.symm.injective (by rw [e,map_zero])

def rename (e : X ≃+ Y) : Clifford X Y where
  map := LinearEquiv.funCongrLeft ℂ ℂ e.symm.toEquiv
  lab := {
    toFun v := (e v.1,v.2.compAddMonoidHom e.symm.toAddMonoidHom)
    invFun v := (e.symm v.1,v.2.compAddMonoidHom e.toAddMonoidHom)
    left_inv v := Prod.ext (e.symm_apply_apply _)
      (DFunLike.ext _ _ (fun _ => by simp))
    right_inv v := Prod.ext (e.apply_symm_apply _)
      (DFunLike.ext _ _ (fun _ => by simp))
    map_add' u v := Prod.ext (map_add _ _ _) rfl }
  gram f g := Equiv.sum_comp e.symm.toEquiv (fun x => conj (f x)*g x)
  act v := by
    refine ⟨1,one_ne_zero,fun f => ?_⟩
    rw [one_smul]
    funext y
    change v.2 (e.symm y)*f (e.symm (y+e v.1)) = v.2 (e.symm y)*f (e.symm y+v.1)
    rw [map_add,e.symm_apply_apply]

end Clifford

theorem Critical.relabel (h : Critical f) (e : X ≃+ Y) : Critical (f ∘ e.symm) :=
  (Clifford.rename e).critical h
end
end AbelPauli
#print axioms AbelPauli.Clifford.outcome
#print axioms AbelPauli.Clifford.critical
