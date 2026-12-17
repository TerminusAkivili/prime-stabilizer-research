import SynthPrepare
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

omit [AddCommGroup X] [Fintype X] [AddCommGroup P] [Fintype P] in
theorem right_scale (f : X → ℂ) (a : P → ℂ) (z : ℂ) :
    pair f (z • a)=z • pair f a := by
  funext x;exact mul_left_comm _ _ _

theorem Sim.run (h : Sim s F a) :
    ∃ (H : s.Θ → I×P → Op (X×P) Y) (v : I → P → ℂ),
      Raw s H ∧ (∀ i,v i≠0) ∧
      ∀ θ i r f (z : ℂ),H θ (i,r) (pair f (z • a))=(z*v i r) • F θ i f := by
  obtain ⟨D,v,h,n,g⟩ := h
  have k := (h.after (Direct.wire _ (AddEquiv.prodComm : Y×P ≃+ P×Y))).seq
    (.free .read)
  refine ⟨_,v,k,n,fun θ i r f z => ?_⟩
  simp only [LinearMap.comp_apply,right_scale,map_smul,g,wire_swap]
  rw [mul_smul]
  rfl

theorem Raw.skip (s : Bench p) (X P : Type) [AddCommGroup X] [Fintype X]
    [AddCommGroup P] [Fintype P] (e : Elementary p Y) (i₀ : I) :
    ∃ H : s.Θ → I×P → Op (X×P) (Y×X),Raw s H ∧
      ∀ θ i f a,∃ y : Y → ℂ,H θ i (pair f a)=pair y f := by
  have t : Raw s (fun _ i => point i₀ i • (LinearMap.id : Op (X×P) (X×P))) :=
    .free (.coin _ (mass_point _))
  have l := (t.after (Direct.wire _ (AddEquiv.prodComm : X×P ≃+ P×X))).seq
    (.free .read)
  have r : Direct s (attach (X:=X) (point (0:Y))) :=
    .free (.prep _ (ray_point _) (mass_point _) e)
  have k := (l.after r).after (Direct.wire _ (AddEquiv.prodComm : X×Y ≃+ Y×X))
  refine ⟨_,k,fun θ i f a => ⟨(point i₀ i.1*a i.2) • point 0,?_⟩⟩
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul,wire_swap]
  change point i₀ i.1 • push _ (attach _ (a i.2 • f))=_
  rw [map_smul,map_smul,smul_smul]
  exact (congrArg (fun t => (point i₀ i.1*a i.2) • t) (wire_swap f (point 0))).trans
    (left_pair _ _ _)

end
end Synthesis
#print axioms Synthesis.Sim.run
#print axioms Synthesis.Raw.skip
