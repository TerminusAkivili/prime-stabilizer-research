import AbelStream
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
variable {A : Op X Y} {B : Op Y Z} {u a : Label X} {v b : Label Y} {w : Label Z}

variable {T : Type} [AddCommGroup T] [Fintype T] {J : Type} [Fintype J]
    {p : ℕ} {ok : Op X T → Prop} {a : (X → ℂ) → ℝ}

/-- The vector y is a refined record of a possibly coarser pure
outcome z. An unseen environment is allowed without a dimension bound. -/
def Hidden {M : Type} (y z : M → ℂ) :=
  ∃ (J : Type) (_ : Fintype J) (v : J → M → ℂ) (i : J), y=v i ∧ PureMarginal v z

theorem Hidden.self {M : Type} (y : M → ℂ) : Hidden y y := by
  exact ⟨Unit,inferInstance,fun _ => y,(),rfl,1,by simp [PureRefinement.density]⟩

theorem Hidden.of_scale {M : Type} (y : M → ℂ) (c : ℂ) : Hidden (c • y) y := by
  exact ⟨Unit,inferInstance,fun _ => c • y,(),rfl,c*conj c,by
    intro i j;simp [PureRefinement.density];ring⟩

theorem Hidden.scale {M : Type} {y z : M → ℂ} (h : Hidden y z) (n : z≠0) :
    ∃ c : ℂ,y=c • z := by
  obtain ⟨_,_,_,j,rfl,h⟩ := h
  exact h.refine n j

theorem Hidden.orbit {y z : T → ℂ} (h : Hidden y z) (n : z≠0) : y=0 ∨ Orbit z y := by
  obtain ⟨_,_,_,j,rfl,h⟩ := h
  exact h.orbit n j

theorem Run.weaken {ok' : Op X T → Prop} (h : Run p ok A a) (r : ∀ G,ok G → ok' G) :
    Run p ok' A a := by
  induction h with
  | quit => exact .quit _
  | accept G e => exact .accept G (r G e)
  | step A m _ ih => exact .step A m ih

theorem Branch.none {B : Op X T} (g : Branch p B) : Static p ok 0 := by
  obtain ⟨J,d,G,q,_,_⟩ := g
  exact ⟨J,d,G,∅,q,by simp,by simp⟩

end
end AbelPauli
#print axioms AbelPauli.Hidden.scale
#print axioms AbelPauli.Run.weaken
