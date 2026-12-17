import SynthDescent
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

variable {M : Subfield ℂ} {Y : Type} {t : Y → ℂ}

/-- A field witness need not already contain the coefficient field. -/
def Joint (t : Y → ℂ) := ∃ L : Subfield ℂ,Kron L ∧ ∀ i,t i∈L

theorem Kron.good_of_le (k : Kron L) (e : L≤M) : L≤good M := by
  intro z g
  let i := Subfield.inclusion e
  obtain ⟨x,y,rfl,h,v⟩ := k.compatible g
  exact ⟨i x,i y,rfl,h,fun σ => v (σ.comp i)⟩

theorem Kron.adjoin_root (k : Kron L) (p : ℕ) [Fact p.Prime] :
    ∃ M : Subfield ℂ,Kron M ∧ K p ≤ M ∧ L≤M := by
  let E := IntermediateField.adjoin L ({root p}:Set ℂ)
  let M := E.toSubfield
  letI := k.finite
  letI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional
    (IsIntegral.of_pow (Nat.zero_lt_of_lt (period_gt p))
      (by rw [(primitive p).pow_eq_one];exact isIntegral_one))
  have h : root p∈M := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have a : L≤M := fun z v => E.algebraMap_mem ⟨z,v⟩
  refine ⟨M,⟨tower_finite L E,?_⟩,K_le h,a⟩
  intro z hz
  change z∈IntermediateField.adjoin L ({root p}:Set ℂ) at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x g => rw [Set.mem_singleton_iff] at g;rw [g];exact good_root h
  | algebraMap x => exact k.good_of_le a x.property
  | add _ _ _ _ u v => exact (good M).add_mem u v
  | inv _ _ u => exact (good M).inv_mem u
  | mul _ _ _ _ u v => exact (good M).mul_mem u v

theorem common_iff : Common p t ↔ Joint t := by
  constructor
  · rintro ⟨L,k,_,h⟩;exact ⟨L,k,h⟩
  rintro ⟨L,k,h⟩
  obtain ⟨M,d,b,e⟩ := k.adjoin_root p
  exact ⟨M,d,b,fun i => e (h i)⟩

end
end Synthesis
#print axioms Synthesis.common_iff
