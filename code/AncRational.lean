import AncFlatten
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
namespace Ancilla
local notation "𝔽" => ZMod p
local notation "χ" => ZMod.stdAddChar

def localRing (p : ℕ) := (D p).map Complex.ofRealHom

omit [Fact p.Prime] in
theorem local_inv (p : ℕ) : (p:ℂ)⁻¹∈localRing p :=
  ⟨(p:ℝ)⁻¹,Subring.subset_closure rfl,by
    change (((p:ℝ)⁻¹:ℝ):ℂ)=_
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]⟩

theorem local_clear (h : z∈localRing p) :
    ∃ n : ℕ,∃ a : ℤ,(p:ℂ)^n*z=a := by
  obtain ⟨x,g,e⟩ := h
  obtain ⟨m,a,u⟩ := (locality p).den x g
  refine ⟨m,a,?_⟩
  rw [← e,mul_comm]
  simpa using congrArg Complex.ofReal u

theorem local_common {v : I → ℂ} (h : ∀ i,v i∈localRing p) :
    ∃ n : ℕ,∀ i,∃ a : ℤ,(p:ℂ)^n*v i=a := by
  choose k a e using fun i => local_clear (h i)
  refine ⟨∑ i,k i,fun i => ?_⟩
  obtain ⟨r,u⟩ := Nat.exists_eq_add_of_le
    (single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ i))
  refine ⟨(p:ℤ)^r*a i,?_⟩
  rw [u,add_comm,pow_add,mul_assoc,e];push_cast;rfl

theorem rational_axis (s : Bench p) (d : Elementary p X)
    (size : 3*p^(2*n)≤Fintype.card X) (par : Fintype.card X%2=p^(2*n)%2)
    (a : ∀ i,∃ x : ℤ,(p:ℂ)^n*f i=x) (b : bracket f f=2) : Gate s (mirror 1 f) := by
  choose v h using a
  have l : liftZ v=(p:ℂ)^n • f := funext fun i => (h i).symm
  have t : energy v=2*((p^(2*n):ℕ):ℤ) := by
    apply (show Function.Injective (fun i : ℤ => (i:ℂ)) from Int.cast_injective)
    dsimp only
    rw [← z_mass,l,bracket_scale_left,bracket_scale,b,map_pow,map_natCast]
    push_cast
    rw [mul_comm 2 n,pow_mul];ring
  have e := flatten s d size par v t
  have g : (p:ℂ)≠0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have u : ((p:ℂ)^(2*n))⁻¹*(conj ((p:ℂ)^n)*(p:ℂ)^n)=1 := by
    rw [map_pow,map_natCast,mul_comm 2 n,pow_mul,← sq,inv_mul_cancel₀ (pow_ne_zero 2 (pow_ne_zero n g))]
  rwa [l,mirror_scale,u] at e

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.local_clear
#print axioms Synthesis.Ancilla.local_common
#print axioms Synthesis.Ancilla.rational_axis
