import SynthSigns
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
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

def gauss (a : 𝔽) : ℂ := ∑ v : 𝔽,χ (a*v^2)

theorem gauss_char (h : p≠2) (a : 𝔽) (v : a≠0) :
    gauss a=∑ x : 𝔽,(quadraticChar 𝔽 x:ℂ)*χ (a*x) := by
  have t : ∑ x : 𝔽,χ (a*x)=0 := by simpa [v] using row_sum (-a)
  have e : ringChar 𝔽≠2 := by rw [ZMod.ringChar_zmod_n];exact h
  conv_rhs => rw [← add_zero (∑ _,_),← t,← sum_add_distrib]
  unfold gauss
  rw [← Fintype.sum_fiberwise (fun x : 𝔽 => x^2)]
  refine sum_congr rfl fun j _ => ?_
  have k : (Fintype.card {x : 𝔽 // x^2=j}:ℂ)=(quadraticChar 𝔽 j:ℂ)+1 := by
    have r := quadraticChar_card_sqrts e j
    rw [Set.toFinset_card] at r
    exact_mod_cast r
  have l (x : {x : 𝔽 // x^2=j}) : x.val^2=j := x.property
  simp only [l,sum_const,card_univ,nsmul_eq_mul,k,add_mul,one_mul]

theorem opposite (h : p≠2) : ∃ a : 𝔽,a≠0 ∧ gauss a= -gauss (1:𝔽) := by
  obtain ⟨a,t⟩ := quadraticChar_exists_neg_one
    (show ringChar 𝔽≠2 from by rw [ZMod.ringChar_zmod_n];exact h)
  have u : a≠0 := by rintro rfl;simp at t
  refine ⟨a,u,?_⟩
  rw [gauss_char h _ u,gauss_char h _ one_ne_zero,← sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a u)
  intro x
  change _= -((quadraticChar 𝔽 (a*x):ℂ)*χ (1*(a*x)))
  rw [map_mul (quadraticChar 𝔽),t,Int.cast_mul,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,neg_neg,one_mul]

theorem shift_square (h : p≠2) {a : 𝔽} (b : a≠0) (y : 𝔽) :
    χ (y^2/(4*a)) * ∑ x : 𝔽,χ (y*x)*χ (a*x^2)=gauss a := by
  have v : (2:𝔽)≠0 := by
    intro q
    exact h (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two |>.mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using q)))
  have w : (4:𝔽)≠0 := by
    rw [show (4:𝔽)=2^2 from by ring];exact pow_ne_zero _ v
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (y/(2*a)))
  intro x
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  change _=a*(x+y/(2*a))^2
  field_simp
  ring

end Ancilla

end
end Synthesis
#print axioms Synthesis.Ancilla.gauss_char
#print axioms Synthesis.Ancilla.opposite
#print axioms Synthesis.Ancilla.shift_square
