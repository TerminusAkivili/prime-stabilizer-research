import SynthCube
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open Polynomial

abbrev Alg := (algebraicClosure ℚ ℂ).toSubfield

theorem transcendental_real (R : Type) [CommRing R] [IsDomain R] [Countable R]
    [Algebra R ℂ] [IsTorsionFree R ℂ] : ∃ x : ℝ,Transcendental R (x:ℂ) := by
  by_contra! k
  apply Set.not_countable_univ (α:=ℝ)
  exact ((Algebraic.countable R ℂ).preimage Complex.ofReal_injective).mono
    (fun x _ => of_not_not (k x))

theorem countable_alg : Countable Alg := by
  apply Set.countable_coe_iff.mpr
  exact (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)

theorem countable_adjoin (A : Subfield ℂ) [Countable A] (x : ℂ) :
    Countable (Algebra.adjoin A ({x}:Set ℂ)) := by
  letI : Countable (Polynomial A) := Cardinal.mk_le_aleph0_iff.mp
    (cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact Set.countable_coe_iff.mpr (Set.countable_range _)

def Independent (x y : ℂ) :=
  Transcendental Alg x ∧ Transcendental (IntermediateField.adjoin Alg ({x}:Set ℂ)) y

theorem independent_reals : ∃ x y : ℝ,Independent x y := by
  letI := countable_alg
  obtain ⟨x,h⟩ := transcendental_real Alg
  letI := countable_adjoin Alg x
  obtain ⟨y,k⟩ := transcendental_real (Algebra.adjoin Alg ({(x:ℂ)}:Set ℂ))
  exact ⟨x,y,h,IntermediateField.transcendental_adjoin_iff.mpr k⟩

theorem Independent.pair {x y : ℂ} (h : Independent x y) :
    AlgebraicIndepOn Alg id ({x,y}:Set ℂ) := by
  have b : AlgebraicIndepOn Alg id ({x}:Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x}:Set ℂ))).mpr h.1
  rw [Set.pair_comm]
  exact b.insert (by rw [Set.image_id];exact IntermediateField.transcendental_adjoin_iff.mp h.2)

theorem Independent.symmetric {x y : ℂ} (h : Independent x y) : Independent y x := by
  have v : x∉({y}:Set ℂ) := by
    rintro (eq : x=y);subst y
    exact h.2 (isAlgebraic_algebraMap (A:=ℂ)
      (⟨_,IntermediateField.mem_adjoin_simple_self Alg x⟩ :
        IntermediateField.adjoin Alg ({x}:Set ℂ)))
  obtain ⟨b,c⟩ := (AlgebraicIndepOn.insert_iff v).mp h.pair
  rw [Set.image_id] at c
  exact ⟨(algebraicIndependent_singleton_iff (⟨y,rfl⟩ : ({y}:Set ℂ))).mp b,
    IntermediateField.transcendental_adjoin_iff.mpr c⟩

end
end Synthesis
#print axioms Synthesis.independent_reals
#print axioms Synthesis.Independent.symmetric
#print axioms Synthesis.Independent.pair
