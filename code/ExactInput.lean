import ExactCatalyst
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
open Matrix
open Weyl (Register)
variable {C : Type} [AddCommGroup C] [Fintype C] {c : C → ℂ} {U : Matrix Y X ℂ}

/-- Applying a catalytic circuit to a free input is an allowed state preparation. -/
theorem Catalyzes.on_ray (h : Catalyzes p c A) (a : Elementary p X) (b : Ray f)
    (u : mass f=1) : Certain p c (A f) := by
  obtain ⟨I,i,F,r,t⟩ := catalytic_iff.mp h
  have g : Direct (cubes p) (attach (X:=C) f) := .free (.prep _ b u a)
  have l := g.seq (Direct.wire _ (AddEquiv.prodComm : C×X ≃+ X×C))
  refine certain_iff.mpr ⟨I,i,_,r.before l,fun j => ?_⟩
  obtain ⟨z,e⟩ := t j
  refine ⟨z,?_⟩
  change F () j (push (AddEquiv.prodComm : C×X ≃+ X×C) (pair c f))=_
  rw [wire_swap,e]

theorem Catalyzes.spectator (h : Catalyzes p c A) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Catalyzes p c (extendOp (Z:=Z) A) := by
  obtain ⟨I,i,F,r,t⟩ := catalytic_iff.mp h
  have b := (r.side (Z:=Z)).before (Direct.wire _ (flipTail X Z C))
  have d := b.after (Direct.wire _ (flipTail Y C Z))
  refine catalytic_iff.mpr ⟨I,i,_,d,fun j => ?_⟩
  obtain ⟨z,e⟩ := t j
  refine ⟨z,fun x => ?_⟩
  funext ⟨⟨y,r⟩,k⟩
  rw [LinearMap.comp_apply,wire_apply,LinearMap.comp_apply]
  have v : column (push (flipTail X Z C) (pair x c)) r=pair (column x r) c := by
    funext i
    rw [column,wire_apply];rfl
  change F () j (column (push (flipTail X Z C) (pair x c)) r) (y,k)=_
  rw [v,e];rfl

theorem Catalyzes.after {D : Op Y Z} (h : Catalyzes p c A) (d : Direct (cubes p) D) :
    Catalyzes p c (D.comp A) := by
  obtain ⟨I,i,F,r,t⟩ := catalytic_iff.mp h
  have u : Direct (cubes p) (extendOp (Z:=C) D) := Raw.side d
  refine catalytic_iff.mpr ⟨I,i,_,r.after u,fun j => ?_⟩
  obtain ⟨z,e⟩ := t j
  refine ⟨z,fun f => ?_⟩
  rw [LinearMap.comp_apply,e,map_smul]
  exact congrArg (z • ·) (extend_pair D (A f) c)

theorem Catalyzes.drop {D : Op X (Y×Z)} (h : Catalyzes p c D)
    (r : Z → ℂ) (e : ∀ f,D f=pair (A f) r) : Catalyzes p c A := by
  have a := h.after (Direct.wire _ (AddEquiv.prodComm : Y×Z ≃+ Z×Y))
  exact a.discard r (fun f => by rw [LinearMap.comp_apply,e,wire_swap])

end
end Synthesis
#print axioms Synthesis.Catalyzes.on_ray
#print axioms Synthesis.Catalyzes.spectator
#print axioms Synthesis.Catalyzes.drop
