import SynthLift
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
variable {P Q : Type} [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q]
    {a : P → ℂ} {b : Q → ℂ}

variable {M : I → Type} [∀ i,Fintype (M i)] {K : ∀ i,s.Θ → M i → Op Y Z}

omit [Fintype I] in
theorem common_pool (k : ∀ i,Prepared s (K i)) (T : Finset I) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Fintype P) (a : P → ℂ),
      a≠0 ∧ Stage s a ∧ ∀ i∈T,Sim s (K i) a := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,inferInstance,point 0,(ray_point _).1,
      .bare _ (fun _ => Subsingleton.elim _ _),by simp⟩
  | @insert i T _ ih =>
    obtain ⟨P,_,_,a,n,u,g⟩ := ih
    obtain ⟨Q,_,_,b,m,v,r⟩ := k i
    refine ⟨P×Q,inferInstance,inferInstance,pair a b,pair_ne n m,u.pair v,fun j e => ?_⟩
    rcases mem_insert.mp e with rfl|h
    · exact r.padLeft n
    exact (g j h).padRight m

theorem Prepared.adapt (h : Prepared s F) (k : ∀ i,Prepared s (K i)) :
    Prepared s (fun θ (l : Σ i,M i) => (K l.1 θ l.2).comp (F θ l.1)) := by
  obtain ⟨P,_,_,a,n,u,g⟩ := h
  obtain ⟨Q,_,_,b,m,v,r⟩ := common_pool k univ
  exact ⟨P×Q,inferInstance,inferInstance,pair a b,pair_ne n m,u.pair v,
    g.adapt (K:=K) (fun i => r i (mem_univ _))⟩

/-- Finite unfolding of all cubic requests, including adaptive continuations
not taken on a particular run. No postselection is hidden in the simulation. -/
theorem Net.prepare (h : Net s F) (t₀ : s.Θ) : Prepared s F := by
  induction h with
  | free t => exact Raw.prepare (.free t)
  | load n => exact Raw.prepare (.load n)
  | reserve => exact Prepared.cubic _ t₀
  | @side X Y J Z _ _ _ _ _ _ _ _ _ a =>
    obtain ⟨P,_,_,b,m,v,r⟩ := a
    exact ⟨P,inferInstance,inferInstance,b,m,v,r.side Z⟩
  | adapt _ _ a b => exact a.adapt b
  | rename _ e a =>
    obtain ⟨P,_,_,b,m,v,r⟩ := a
    exact ⟨P,inferInstance,inferInstance,b,m,v,r.rename e⟩

end
end Synthesis
#print axioms Synthesis.common_pool
#print axioms Synthesis.Net.prepare
