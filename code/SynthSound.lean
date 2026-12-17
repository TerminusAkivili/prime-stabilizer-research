import SynthNet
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

theorem Net.record (h : Net s F) (t : s.Θ) : Nonempty I := by
  by_contra! z
  have v := (h.balanced t).column (0:X) 0
  simp at v

theorem Net.out (h : Net s F) (t : s.Θ) (e : Elementary p X) : Elementary p Y := by
  induction h with
  | free u => exact (schedule u e).1
  | load n => exact both e (multi s.elementary _)
  | reserve => exact both e (triple p)
  | side _ ih =>
    have k := separate_axes e;exact both (ih k.1) k.2
  | adapt h _ ih ik => exact ik (Classical.choice (h.record t)) (ih e)
  | rename _ _ ih => exact ih e

theorem Net.over (h : Net s F) (t : s.Θ) (e : Elementary p X) (b : K p≤L)
    (k : Over L (s.state t)) : ∀ i,Over L (matrix (F t i)) := by
  induction h with
  | free u => exact fun i => (scheduled_over u e i).mono b
  | load n => exact fun _ => (k.power n).attach
  | reserve => exact fun _ => ((cubic_defined p).mono b).attach
  | side _ ih => exact fun i => (ih (separate_axes e).1 i).side
  | adapt h _ ih ik => exact fun i => (ik i.1 (h.out t e) i.2).comp (ih e i.1)
  | rename _ r ih => exact fun j => ih e (r j)

theorem Net.weighted (h : Net s F) (t : s.Θ) (e : Elementary p X)
    (k : Dens (ringP p) (s.state t)) : Weighted (ringP p) (F t) := by
  induction h with
  | free u => exact (schedule u e).2
  | load n =>
    exact Weighted.of_all (load_total (copies n (s.state t)) (by rw [mass_copies,s.unit,one_pow]))
      (fun _ => (k.power n).attach)
  | reserve => exact Weighted.of_all (load_total _ (unit_cubic p)) (fun _ => (cubic_density p).attach)
  | side _ ih => exact (ih (separate_axes e).1).side
  | @adapt X Y Z J _ _ _ _ _ _ _ F M _ G h _ ih ik =>
    exact (ih e).adapt (G:=fun j => G j t) (fun j => ik j (h.out t e))
  | rename _ r ih => exact (ih e).rename r

end
end Synthesis
#print axioms Synthesis.Net.out
#print axioms Synthesis.Net.over
#print axioms Synthesis.Net.weighted
