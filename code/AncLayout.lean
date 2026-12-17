import AncRows
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open RankTransfer AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    [AddCommGroup Z] [Fintype Z] {f g : X → ℂ} {A : Op X Y} {B : Op Y Z}
    {u : Label X}
open Postselect (Triple cubic)
open RegisterPath (normal normal_sq normal_ne)
open Planar (cubicUnit unit_cubic)
variable {s : Bench p} {I J : Type} [Fintype I] [Fintype J]
    {F : s.Θ → I → Op X Y} {G : s.Θ → J → Op Y Z}
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

-- A zero slice and a one slice, with a third region for unused levels.
abbrev Wall (p : ℕ) (X : Type) := ZMod p × ZMod p × X
abbrev low (p : ℕ) (X : Type) [Zero X] : Wall p X := (0,0,0)
abbrev high (p : ℕ) [Fact p.Prime] (X : Type) [Zero X] : Wall p X := (0,1,0)

def rowPair (p : ℕ) [Fact p.Prime] (X : Type) [Zero X] (Y : Type) [AddCommGroup Y] :
    Dual Y ⊕ Dual Y → Dual Y × Wall p X :=
  Sum.elim (fun i => (i,low p X)) (fun i => (i,high p X))

omit [Fintype X] [Fintype Y] in
theorem pair_inj (p : ℕ) [Fact p.Prime] :
    Function.Injective (rowPair p X Y) := by
  rintro (x|x) (y|y) h <;> simp [rowPair,low,high] at h ⊢ <;> exact h

omit [Fintype X] in
theorem layout (S : Finset X) (d : S ≃ Dual Y ⊕ Dual Y) (p : ℕ) [Fact p.Prime] :
    ∃ a : X ↪ Dual Y × Wall p X,
      (∀ x∈S,wave Y (low p X) (high p X) (a x)=1 ∨
        wave Y (low p X) (high p X) (a x)= -1) ∧
      (∀ x∉S,wave Y (low p X) (high p X) (a x)=0) ∧
      ∀ y∉Set.range a,wave Y (low p X) (high p X) y=0 := by
  let a (x : X) : Dual Y × Wall p X :=
    if h : x∈S then rowPair p X Y (d ⟨x,h⟩) else (0,1,0,x)
  have inS (x : X) (h : x∈S) : a x=rowPair p X Y (d ⟨x,h⟩) := dif_pos h
  have off (x : X) (h : x∉S) : a x=(0,1,0,x) := dif_neg h
  have disj (u : Dual Y ⊕ Dual Y) (x : X) : rowPair p X Y u≠(0,1,0,x) := by
    cases u <;> simp [rowPair,low,high]
  have inj : Function.Injective a := by
    intro x y e
    by_cases r : x∈S <;> by_cases t : y∈S
    · rw [inS x r,inS y t] at e
      exact congrArg Subtype.val (d.injective (pair_inj p e))
    · rw [inS x r,off y t] at e;exact (disj _ _ e).elim
    · rw [off x r,inS y t] at e;exact (disj _ _ e.symm).elim
    rw [off x r,off y t] at e;exact congrArg (fun i => i.2.2.2) e
  refine ⟨⟨a,inj⟩,?_,?_,?_⟩
  · intro x h
    change wave _ _ _ (a x)=_ ∨ wave _ _ _ (a x)=_
    rw [inS _ h]
    cases d ⟨x,h⟩ <;> simp [rowPair,wave,point,low,high]
  · intro x h
    change wave _ _ _ (a x)=_
    rw [off _ h];simp [wave,point,low,high]
  have r (u : Dual Y ⊕ Dual Y) : rowPair p X Y u∈Set.range a :=
    ⟨_,(inS _ (d.symm u).property).trans (by rw [d.apply_symm_apply])⟩
  rintro ⟨y,z⟩ t
  have x : z≠low p X := by rintro rfl;exact t (r (.inl y))
  have u : z≠high p X := by rintro rfl;exact t (r (.inr y))
  simp [wave,point,x,u]

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.layout
