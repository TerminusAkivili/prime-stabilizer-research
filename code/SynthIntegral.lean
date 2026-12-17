import SynthProduct
import SynthLocal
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
variable {c : X → ℂ} {t : Y → ℂ} {a₀ : Y} {all : Bool}

open Deterministic (density)

theorem Certain.integral (h : Certain p c t) (e : Elementary p X) (n : c≠0)
    (m : mass t=1) (x : Y×Y) : IsIntegral (D p) (density t x) :=
  integral_down (Deterministic.product_integral (ringP p) (ringP p) c n t (h.product e n m) x)

theorem Certain.denominator (h : Certain p c t) (e : Elementary p X) (u : c≠0)
    (m : mass t=1) (v : 0<n) (x : Y×Y) (k : density t x=(n:ℂ)⁻¹) : ∃ j,n=p^j := by
  have b := h.integral e u m x
  rw [k] at b;exact reciprocal_test v b

end
end Synthesis
#print axioms Synthesis.Certain.integral
#print axioms Synthesis.Certain.denominator
