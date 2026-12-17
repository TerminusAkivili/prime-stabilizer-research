import SynthDilation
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

/-- Square Clifford and Toffoli circuits with wire relabelings. -/
inductive CliffTof (p : ℕ) [Fact p.Prime] :
    {X Y : Type} → [AddCommGroup X] → [AddCommGroup Y] →
    [Fintype X] → [Fintype Y] → Op X Y → Prop
  | turn {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
      (T : Clifford X Y) : CliffTof p T.map.toLinearMap
  | multiply : CliffTof p (push (tof (p:=p)))
  | seq {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] {A : Op X Y} {B : Op Y Z}
      (a : CliffTof p A) (b : CliffTof p B) : CliffTof p (B.comp A)
  | side {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      [Fintype X] [Fintype Y] [Fintype Z] {A : Op X Y}
      (a : CliffTof p A) : CliffTof p (extendOp (Z:=Z) A)

theorem CliffTof.gate (s : Bench p) (a : CliffTof p A) : Gate s A := by
  induction a with
  | turn T => exact Synthesis.turn s T
  | multiply => exact Synthesis.multiply s
  | seq _ _ a b => exact a.seq b
  | side _ a => exact a.side _

/-- Optional comparison with the sufficient direction in Deaconu,
Corollary 7.3. The classification theorems use Ancilla.odd_implements,
which constructs all required circuits with clean ancillas. -/
def Deaconu (p : ℕ) [Fact p.Prime] :=
  5≤p → ∀ n,3≤n → ∀ V : Matrix (Register p n) (Register p n) ℂ,InRing p V →
    Vᴴ*V=1 → (V.det=1 ∨ V.det= -1) → CliffTof p (linear V)

def Implements (s : Bench p) :=
  ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] {V : Matrix Y X ℂ},Elementary p X → Elementary p Y →
    InRing p V → Vᴴ*V=1 → Gate s (linear V)

theorem large (s : Bench p) (g : 5≤p) (a : Deaconu p) : Implements s := by
  intro X Y _ _ _ _ _ V e d v q
  obtain ⟨n,W,i,j,u,h,k,m,r⟩ := square_extension v q
  exact ((a g n u W h k m).gate s).compress e d (reg _ _) i.injective j.injective r

end
end Synthesis
#print axioms Synthesis.CliffTof.gate
#print axioms Synthesis.large
