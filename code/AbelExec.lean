import AbelMeasurements
open Finset RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open scoped Classical BigOperators
namespace AbelPauli
noncomputable section
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z]
    {f g : X → ℂ}
open Real Postselect
variable {d n k p : ℕ} {γ a b : ℝ} {J : Type} [Fintype J]
    {V : J → Type} [∀ j,AddCommGroup (V j)] [∀ j,Fintype (V j)]

/-- The operational constraints of a channel follow from its circuit.
In particular there is no hypothesis about how an unknown program acts
on entangled inputs. -/
theorem Exec.sound {A : ∀ j, Op X (V j)} (e : Exec A) :
    Balanced A ∧ ∀ j,Safe (A j) := by
  induction e with
  | unitary T => exact ⟨(Channel.turn T).total,(Channel.turn T).safe⟩
  | ancilla v h t => exact ⟨(Channel.prep _ h t).total,(Channel.prep _ h t).safe⟩
  | random s h => exact ⟨(Channel.coin _ s h).total,(Channel.coin _ s h).safe⟩
  | read => exact ⟨(Channel.read _ _).total,(Channel.read _ _).safe⟩
  | mask s => exact ⟨(Channel.mask s).total,(Channel.mask s).safe⟩
  | split s z hz => exact ⟨(Channel.split s z hz).total,(Channel.split s z hz).safe⟩
  | measure l => exact ⟨(Channel.pause l).total,(Channel.pause l).safe⟩
  | spectator h ih => exact ⟨ih.1.spectator,fun i => (ih.2 i).extendOp⟩
  | «repeat» h ih => exact ⟨ih.1.batch _,fun s => together_safe _ (fun _ => ih.2 _)⟩
  | @bind X J _ _ _ V _ _ A h L _ W _ _ B k ih ik =>
    refine ⟨?_,fun u => ((ik u.1).2 u.2).comp (ih.2 _)⟩
    intro f g
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (ih.1 f g)
    exact sum_congr rfl (fun i _ => (ik i).1 (A i f) (A i g))

def Exec.realize {A : ∀ j, Op X (V j)} (e : Exec A) : Channel X J V :=
  ⟨A,e,e.sound.1,e.sound.2⟩

end
end AbelPauli
#print axioms AbelPauli.Exec.sound
