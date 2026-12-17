import AbelAxes
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {H : AddSubgroup (Label X)} {p : ℕ} [Fact p.Prime]
namespace Draw
variable (hp : ∀ x:H,p • x=0)

omit [Fintype X] in
theorem vector (t : ZMod p) (i : Draw H) :
    letI := AddCommGroup.zmodModule hp
    along t i = (t • i.val).val := by
  letI := AddCommGroup.zmodModule hp
  have k : t.val • i.val = t • i.val := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  exact congrArg Subtype.val k

include hp
omit [Fintype X] in
theorem along_add (a b : ZMod p) (i : Draw H) :
    along (a+b) i = along a i + along b i := by
  letI := AddCommGroup.zmodModule hp
  rw [vector hp,vector hp,vector hp,add_smul];rfl

omit [Fintype X] in
theorem scale_perm (h : ZMod p) (nh : h ≠ 0) :
    ∃ σ : Draw H ≃ Draw H, ∀ i, along h i = lab (σ i) := by
  letI := AddCommGroup.zmodModule hp
  let e : H ≃ H := Equiv.smulRight nh
  have k (x : H) : x ≠ 0 ↔ e x ≠ 0 := by
    change x≠0 ↔ h • x≠0
    simp [nh]
  exact ⟨Equiv.subtypeEquiv e k,vector hp h⟩

def circle (hp : ∀ x:H,p • x=0) (i : Draw H) : ZMod p ≃+ K i :=
  letI := AddCommGroup.zmodModule hp
  let g : ZMod p →+ K i :=
    ⟨⟨fun t => ⟨along t i,(K i).nsmul_mem (AddSubgroup.mem_zmultiples _) t.val⟩,
      Subtype.ext (by simp [along])⟩,fun a b => Subtype.ext (along_add hp a b i)⟩
  AddEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b e => by
      have t : along a i=along b i := congrArg Subtype.val e
      rw [vector hp,vector hp] at t
      exact smul_left_injective (ZMod p) i.property (Subtype.ext t),
      by rw [ZMod.card,size hp]⟩)

def mode (hp : ∀ x:H,p • x=0) (i : Draw H) : ZMod p ≃ Dual (K i) :=
  let v (s : ZMod p) := ZMod.stdAddChar.compAddMonoidHom
    ((AddMonoidHom.mulRight s).comp (circle hp i).symm.toAddMonoidHom)
  Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b e => by
      have t := DFunLike.congr_fun e (circle hp i 1)
      simp only [v,AddChar.compAddMonoidHom_apply,AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply,AddMonoidHom.mulRight_apply,
        one_mul] at t
      exact ZMod.injective_stdAddChar t,by rw [ZMod.card,AddChar.card_eq,size hp]⟩)

theorem mode_eval (i : Draw H) (s t : ZMod p) :
    mode hp i s (circle hp i t)=ZMod.stdAddChar (t*s) := by
  change ZMod.stdAddChar ((circle hp i).symm (circle hp i t)*s)=_
  rw [AddEquiv.symm_apply_apply]

end Draw

end
end AbelPauli
#print axioms AbelPauli.Draw.circle
#print axioms AbelPauli.Draw.mode_eval
