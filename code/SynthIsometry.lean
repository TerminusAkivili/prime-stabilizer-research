import SynthDescentSmall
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

theorem small_columns (s : Bench p) (h : SmallPrime p) (d : Elementary p X) :
    Columns s X := by
  intro f a k x
  obtain ⟨n,g⟩ := common_power h k
  clear k
  induction n generalizing f with
  | zero =>
    rw [pow_zero,one_smul] at g
    exact end_step s h d a g x
  | succ n ih =>
    obtain ⟨T,t,k,e⟩ := lower_level s h d a g
    exact (ih (T f) ((t.mass f).trans a) k).before t e

theorem implements_small (s : Bench p) (h : SmallPrime p) : Implements s :=
  small s (fun n => small_columns s h (reg p n))

theorem synthesis (s : Bench p) (h : Deaconu p) : Implements s := by
  by_cases e : 5≤p
  · exact large s e h
  have v := (Fact.out:p.Prime).two_le
  have k : p≠4 := by
    rintro rfl
    exact (by decide : ¬Nat.Prime 4) Fact.out
  apply implements_small
  unfold SmallPrime;omega

theorem unconditional_two (s : Bench 2) : Implements s := implements_small s (.inl rfl)
theorem unconditional_three (s : Bench 3) : Implements s := implements_small s (.inr rfl)

theorem Implements.operator (h : Implements s) (e : Elementary p X) (d : Elementary p Y)
    (a : InRing p (array A)) (m : Preserves A) : Gate s A := by
  have b := h e d a ((gram_iff _).mpr (by rwa [linear_array]))
  rwa [linear_array] at b

end
end Synthesis
#print axioms Synthesis.unconditional_two
#print axioms Synthesis.unconditional_three
#print axioms Synthesis.synthesis
#print axioms Synthesis.Implements.operator
