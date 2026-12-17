import PaperPrime
import AbelRealize
import AbelApprox
import AbelExact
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
open Fidelity (joint power)
variable {L I : Type} [Fintype I] [Fintype L] {d n k p : ℕ} {a b γ : ℝ}

open Planar
variable {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)

theorem odd_ring (p : ℕ) [Fact p.Prime] (hp : p≠2) : (2:ZMod p)≠0 := by
  intro e
  have t : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using e)
  exact hp (((Nat.dvd_prime Nat.prime_two).mp t).resolve_left (Fact.out:p.Prime).ne_one)

include S in
theorem exact_from_residue
    (binary : 2∣d → ∀ n : ℕ, (2:ℝ)^((n:ℝ)/200) ≤ rank (copies n (cubicUnit 2))) :
    ExactInput d := by
  rintro ⟨p,hp⟩ n
  haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  change _ ≤ (rank (copies n (cubicUnit p)):ℝ)
  by_cases t : p=2
  · subst p;exact binary (Nat.mem_primeFactors.mp hp).2.1 n
  rw [rank_prime p]
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show (n:ℝ)/200≤n/100 by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans
    (residue_rank S (odd_ring p t) n)

theorem approx_from_residue (corr : WireCorrelation (rectangles S))
    (binary : 2∣d → ∀ (n : ℕ) (v : (Fin n → Triple 2) → ℂ), v≠0 →
      Weyl.fidelity (copies n (cubicUnit 2)) v ≤ rank v*(2:ℝ)^(-((n:ℝ)/5000))) :
    ApproxInput d := by
  rintro ⟨p,hp⟩ n v hv
  haveI : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  change (Fin n → Triple p) → ℂ at v
  by_cases t : p=2
  · subst p;exact binary (Nat.mem_primeFactors.mp hp).2.1 n v hv
  rw [rank_prime p]
  refine (residue_fidelity S corr (odd_ring p t) v hv).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (Nat.cast_nonneg _))
  linarith [Nat.cast_nonneg (α:=ℝ) n]

include S in
/-- For odd d the rank input is obtained entirely from the residue
path of the first manuscript. It does not need a shear graph bound. -/
theorem odd_exact (odd : ¬2∣d) : ExactInput d :=
  exact_from_residue S (fun h => False.elim (odd h))

theorem odd_approx (corr : WireCorrelation (rectangles S)) (odd : ¬2∣d) :
    ApproxInput d := approx_from_residue S corr (fun h => False.elim (odd h))

end
end AbelPauli
#print axioms AbelPauli.one_copy_full
#print axioms AbelPauli.Channel.records
#print axioms AbelPauli.Channel.mean
#print axioms AbelPauli.Draw.logical
#print axioms AbelPauli.Draw.one_measurement
#print axioms AbelPauli.large_sector
#print axioms AbelPauli.Lift.stop_weight
#print axioms AbelPauli.Exec.sound
#print axioms AbelPauli.can_iff
#print axioms AbelPauli.scores_eq
#print axioms AbelPauli.physical_conversion
#print axioms AbelPauli.exact_products
#print axioms AbelPauli.approx_products
#print axioms AbelPauli.exact_from_residue
#print axioms AbelPauli.approx_from_residue
