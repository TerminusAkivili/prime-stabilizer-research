import AncReflect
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

theorem axis_induction (s : Bench p) (e : Elementary p X) (size : 3*p^n≤Fintype.card X)
    (par : Fintype.card X%2=p^n%2) (v : X → ℤ) (h : energy v=2*((p^n:ℕ):ℤ))
    (d : (energy v-weight v).toNat≤k) : Gate s (mirror ((p^n:ℕ):ℂ)⁻¹ (liftZ v)) := by
  have base (u : X → ℤ) (m : energy u=2*((p^n:ℕ):ℤ)) (w : weight u=energy u) :
      Gate s (mirror ((p^n:ℕ):ℂ)⁻¹ (liftZ u)) := by
    obtain ⟨l,a⟩ := maximal w
    rw [m] at a
    rw [Nat.cast_pow]
    apply flat s e (used u) (by exact_mod_cast a)
    · intro i b
      exact (l i b).imp (fun z => by simp [liftZ,z]) (fun z => by simp [liftZ,z])
    intro x b
    have t : u x=0 := by simpa [used] using b
    simp [liftZ,t]
  induction k generalizing v with
  | zero =>
    have := weight_le v
    exact base v h (by omega)
  | succ k ih =>
    rcases (weight_le v).eq_or_lt with t|t
    · exact base v h t
    obtain ⟨a,b,m,u,r,l,w⟩ := split_axis h size par t
    exact children (pow_pos (Fact.out:p.Prime).pos n) h m u r (ih a u (by omega)) (ih b r (by omega))

/-- The extra register can be arbitrarily large. Thus the integer axes
may have squared length twice any prime power compatible with the parity. -/
theorem flatten (s : Bench p) (e : Elementary p X) (size : 3*p^n≤Fintype.card X)
    (par : Fintype.card X%2=p^n%2) (v : X → ℤ) (h : energy v=2*((p^n:ℕ):ℤ)) :
    Gate s (mirror ((p:ℂ)^n)⁻¹ (liftZ v)) := by
  simpa only [Nat.cast_pow] using axis_induction s e size par v h le_rfl

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.flatten
