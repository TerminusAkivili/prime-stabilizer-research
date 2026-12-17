import SynthStage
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

/-- A simulation using a previously prepared pool. The pure residual
state depends on the record, is never zero and is independent of both the
input vector and the unknown parameter. -/
def Sim (s : Bench p) (F : s.Θ → I → Op X Y) (a : P → ℂ) :=
  ∃ (H : s.Θ → I → Op (X×P) (Y×P)) (v : I → P → ℂ), Raw s H ∧
    (∀ i,v i≠0) ∧ ∀ θ i f,H θ i (pair f a)=pair (F θ i f) (v i)

def Prepared (s : Bench p) (F : s.Θ → I → Op X Y) :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Fintype P) (a : P → ℂ),
    a≠0 ∧ Stage s a ∧ Sim s F a

theorem Raw.sim (h : Raw s F) (n : a≠0) : Sim s F a :=
  ⟨_,fun _ => a,h.side,fun _ => n,fun _ _ _ => extend_pair _ _ _⟩

theorem Raw.prepare (h : Raw s F) : Prepared s F :=
  ⟨Unit,inferInstance,inferInstance,point 0,(ray_point _).1,
    .bare _ (fun _ => Subsingleton.elim _ _),h.sim (ray_point _).1⟩

theorem Prepared.cubic (s : Bench p) (t₀ : s.Θ) :
    Prepared s (fun _ (_ : Unit) => attach (X:=X) (cubicUnit p)) := by
  have n : cubicUnit p≠0 := fun e => zero_ne_one ((mass_zero _).mpr e |>.symm.trans (unit_cubic p))
  refine ⟨Triple p,inferInstance,inferInstance,_,n,Stage.cubic s t₀,_,fun _ => point 0,
    Raw.free (.prep _ (ray_point _) (mass_point _) (triple p)),
    fun _ => (ray_point _).1,fun _ _ _ => rfl⟩

theorem Sim.rename (h : Sim s F a) (e : J ≃ I) :
    Sim s (fun θ j => F θ (e j)) a := by
  obtain ⟨H,v,h,n,r⟩ := h
  exact ⟨_,v ∘ e,h.rename e,fun _ => n _,fun _ _ _ => r _ _ _⟩

theorem Sim.side (h : Sim s F a) (Z : Type) [AddCommGroup Z] [Fintype Z] :
    Sim s (fun θ i => extendOp (Z:=Z) (F θ i)) a := by
  obtain ⟨H,v,h,n,r⟩ := h
  have t := ((h.side (Z:=Z)).before (Direct.wire _ (flipTail X Z P))).after
    (Direct.wire _ (flipTail Y P Z))
  refine ⟨_,v,t,n,fun θ i f => ?_⟩
  let B := (push (flipTail Y P Z)).comp ((extendOp (Z:=Z) (H θ i)).comp (push (flipTail X Z P)))
  suffices e : B.comp (attach a)=(attach (v i)).comp (extendOp (Z:=Z) (F θ i)) from
    DFunLike.congr_fun e f
  apply basis_ext
  rintro ⟨x,z⟩
  simp only [B,LinearMap.comp_apply,point_pair]
  change push (flipTail Y P Z) (extendOp (H θ i)
    (push (flipTail X Z P) (pair (pair (point x) (point z)) a)))=_
  rw [wire_flip,extend_pair,r,wire_flip,extend_pair]
  rfl

end
end Synthesis
#print axioms Synthesis.Sim.side
#print axioms Synthesis.Prepared.cubic
