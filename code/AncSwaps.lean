import AncRational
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

theorem swaps (s : Bench p) (u v : I → Z → ℂ)
    (a : ∀ i j,bracket (u i) (u j)=if i=j then 1 else 0)
    (b : ∀ i j,bracket (v i) (v j)=if i=j then 1 else 0)
    (c : ∀ i j,bracket (u i) (v j)=0)
    (g : ∀ i,bracket (u i-v i) (u i-v i)=2 → Gate s (mirror 1 (u i-v i))) :
    ∃ D : Op Z Z,Gate s D ∧ ∀ i,D (u i)=v i := by
  have d (i j : I) : bracket (v i) (u j)=0 := by rw [← bracket_symm,c,map_zero]
  have t (i : I) : Gate s (mirror 1 (u i-v i)) := by
    apply g
    rw [sub_right,sub_left,sub_left,a,b,c,d]
    norm_num
  suffices ∀ S : Finset I,∃ D : Op Z Z,Gate s D ∧ ∀ i,D (u i)=if i∈S then v i else u i by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,identity s Z,fun i => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨D,h,e⟩ := ih
    refine ⟨_,h.seq (t i),fun j => ?_⟩
    rw [LinearMap.comp_apply,e,mirror_apply,sub_left]
    by_cases l : j=i
    · subst j;simp [hi,a,d]
    by_cases m : j∈S <;> simp [m,l,Ne.symm l,a,b,c,d]

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.swaps
