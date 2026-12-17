import AbelRead
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}

/-- A fixed change of coordinates for one Pauli measurement. -/
structure Axis (u : Label X) where
  Y : Type
  [grp : AddCommGroup Y]
  [fin : Fintype Y]
  tr : Clifford X Y
  clock : IsClock (tr.lab u)

attribute [instance] Axis.grp Axis.fin

variable {u : Label X}

theorem axis_exists (hp : (addOrderOf u).Prime) : Nonempty (Axis u) := by
  rcases diagonalize hp with ⟨T,h⟩|⟨T,h⟩ <;> exact ⟨⟨_,T,h⟩⟩

namespace Axis
variable (a : Axis u)

abbrev site := silence (a.tr.lab u).2

theorem size (hp : (addOrderOf u).Prime) :
    addOrderOf u * Fintype.card a.site = Fintype.card X := by
  rw [a.tr.size,← a.tr.lab.addOrderOf_eq u]
  exact clock_order (by rwa [a.tr.lab.addOrderOf_eq]) a.clock

theorem smaller (hp : (addOrderOf u).Prime) : Fintype.card a.site < Fintype.card X := by
  rw [← a.size hp]
  exact lt_mul_of_one_lt_left Fintype.card_pos hp.one_lt

def decode (x : a.Y) : (X → ℂ) →ₗ[ℂ] (a.site → ℂ) :=
  (pull a.site.subtype x).comp a.tr.map.toLinearMap

def encode (x : a.Y) : (a.site → ℂ) →ₗ[ℂ] (X → ℂ) :=
  a.tr.symm.map.toLinearMap.comp (push a.site.subtype x)

theorem decode_safe (x : a.Y) : Safe (a.decode x) :=
  (pull_safe _ _).comp a.tr.safe

theorem encode_safe (x : a.Y) : Safe (a.encode x) :=
  a.tr.symm.safe.comp (push_safe _ _)

theorem isometry (x : a.Y) (g : a.site → ℂ) : mass (a.encode x g) = mass g :=
  (a.tr.symm.mass_eq _).trans (push_mass _ _ Subtype.val_injective _)

theorem projected (x : a.Y) (ne : a.decode x f≠0) : Outcome u f (a.encode x (a.decode x f)) := by
  have k := a.tr.symm.outcome (clock_projection a.clock x (f:=a.tr.map f) ne)
  simpa only [Clifford.symm,AddEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] using k

theorem accepts (h : Outcome u f g) (ng : ¬Ray g) :
    ∃ x : a.Y, a.decode x f≠0 ∧ ¬Ray (a.decode x f) := by
  obtain ⟨x,e⟩ := clock_decode a.clock (a.tr.outcome h)
  have k : a.encode x (a.decode x f)=g := (congrArg a.tr.map.symm e).trans
    (a.tr.map.symm_apply_apply _)
  have t : a.encode x (a.decode x f)≠0 := k.symm ▸ h.nz
  exact ⟨x,fun i => t (by rw [i,map_zero]),fun r =>
    ng (k ▸ (a.encode_safe x).on_vec r t)⟩

end Axis

end
end AbelPauli
#print axioms AbelPauli.Axis.projected
#print axioms AbelPauli.Axis.accepts
