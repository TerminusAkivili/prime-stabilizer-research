import AncSwaps
import SynthPost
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

open Weyl (Register)

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Fintype X] [Fintype Z]
    [Fact p.Prime] in
theorem clear_entry {b : Y → Z} (j : Function.Injective b) (x : X) (r : Z)
    (h : ∀ y,∃ m : ℤ,(p:ℂ)^n*A (point x) y=m) (w : Z) :
    ∃ m : ℤ,(p:ℂ)^n*(point r-push b (A (point x))) w=m := by
  have f : ∃ m : ℤ,(p:ℂ)^n*push b (A (point x)) w=m := by
    by_cases g : w∈Set.range b
    · obtain ⟨y,rfl⟩ := g;rw [pushed j];exact h y
    rw [pushed_off b _ g];exact ⟨0,by simp⟩
  obtain ⟨m,t⟩ := f
  rw [Pi.sub_apply,mul_sub,t]
  by_cases k : w=r
  · exact ⟨(p:ℤ)^n-m,by simp [point,k]⟩
  exact ⟨-m,by simp [point,k]⟩

/-- Implement the columns in disjoint input and output spaces. -/
theorem rational (s : Bench p) (odd : p≠2) (e : Elementary p X) (d : Elementary p Y)
    (h : ∀ x y,A (point x) y∈localRing p) (iso : Preserves A) : Gate s A := by
  obtain ⟨k,l⟩ := local_common (fun i : X×Y => h i.1 i.2)
  obtain ⟨m,⟨r⟩⟩ := fit p ((X⊕Y)⊕Fin (3*p^(2*k)))
  let a : X ↪ Register p m := ⟨fun x => r (.inl (.inl x)),
    r.injective.comp (Sum.inl_injective.comp Sum.inl_injective)⟩
  let b : Y ↪ Register p m := ⟨fun y => r (.inl (.inr y)),
    r.injective.comp (Sum.inl_injective.comp Sum.inr_injective)⟩
  have dis (x : X) : a x∉Set.range b := by
    rintro ⟨y,t⟩
    have g := r.injective t
    cases g
  have size : 3*p^(2*k)≤Fintype.card (Register p m) := by
    have t := Fintype.card_le_of_injective r r.injective
    rw [Fintype.card_sum,Fintype.card_fin] at t
    exact (Nat.le_add_left _ _).trans t
  have o := (Fact.out:p.Prime).odd_of_ne_two odd
  have par : Fintype.card (Register p m)%2=p^(2*k)%2 := by
    rw [reg_size,Nat.odd_iff.mp (show Odd (p^m) from o.pow),Nat.odd_iff.mp (show Odd (p^(2*k)) from o.pow)]
  obtain ⟨D,g,t⟩ := swaps s (fun x => point (a x)) (fun x => push b (A (point x)))
    (fun i j => by simp [first_point,point])
    (fun i j => by rw [pushed_gram b.injective,iso,first_point];rfl)
    (fun i j => by rw [first_point];exact pushed_off b _ (dis i))
    (fun i t => rational_axis s (reg p m) size par
      (clear_entry b.injective i _ (fun y => l (i,y))) t)
  exact g.compress e d (reg p m) a.injective b.injective t

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.rational
