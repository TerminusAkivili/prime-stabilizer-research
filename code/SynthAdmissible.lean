import SynthNormal
import SynthCompositum
import SynthIntegral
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

/-- Normalized projectors and Choi coefficients will use this same predicate. -/
def Admissible (p : ℕ) {I : Type} (g : I → ℂ) :=
  Joint g ∧ ∀ i,IsIntegral (D p) (g i)

theorem Certain.rescale (h : Certain p c t) (r : ℂ) (a : r≠0) :
    Certain p c (r • t) := by
  obtain ⟨I,i,F,q,b⟩ := h
  refine ⟨I,i,F,q,fun j => ?_⟩
  obtain ⟨z,d⟩ := b j
  exact ⟨z/r,by rw [d,← left_pair,smul_smul,div_mul_cancel₀ z a]⟩

omit [AddCommGroup Y] in
theorem density_mem (k : Kron L) {r : ℂ} (a : r≠0) (m : mass t=1)
    (e : ∀ j,(r • t) j∈L) (x : Y×Y) : density t x∈L := by
  have g : conj r*r∈L := by
    have v : bracket (r • t) (r • t)∈L := L.sum_mem fun j _ => L.mul_mem (k.star (e j)) (e j)
    rwa [bracket_scale_left,bracket_scale,bracket_self,m,Complex.ofReal_one,mul_one] at v
  have w := L.div_mem (L.mul_mem (e x.1) (k.star (e x.2))) g
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,mul_mul_mul_comm,
    mul_comm r (conj r),mul_div_cancel_left₀ _ (mul_ne_zero (by simpa) a)] at w
  exact w

theorem Certain.admissible (h : Certain p c t) (e : Elementary p X) (n : c≠0)
    (m : mass t=1) : Admissible p (density t) := by
  have u : t≠0 := (mass_zero t).not.mp (by rw [m];exact one_ne_zero)
  obtain ⟨i,a⟩ := Function.ne_iff.mp u
  change t i≠0 at a
  have b := (h.rescale (t i)⁻¹ (inv_ne_zero a)).normal n
    (a₀:=i) (inv_mul_cancel₀ a) e
  obtain ⟨L,k,_,g⟩ := common_of_normal b n
  exact ⟨⟨L,k,density_mem k (inv_ne_zero a) m g⟩,h.integral e n m⟩

end
end Synthesis
#print axioms Synthesis.Certain.admissible
