import ExactState
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

def surd (d : ℕ) := (Real.sqrt d : ℂ)

@[simp] theorem surd_sq (d : ℕ) : surd d^2=d := by
  rw [surd,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

@[simp] theorem surd_conj (d : ℕ) : conj (surd d)=surd d := Complex.conj_ofReal _

theorem surd_ne {d : ℕ} (h : 0<d) : surd d≠0 := by
  unfold surd;exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast h : (0:ℝ)<d)).ne'

theorem surd_integral (A : Type) [CommRing A] [Algebra A ℂ] (d : ℕ) :
    IsIntegral A (surd d) := by
  apply IsIntegral.of_pow (by decide : 0<2)
  rw [surd_sq]
  simpa using (isIntegral_algebraMap (R:=A) (A:=ℂ) (x:=(d:A)))

theorem good_surd {d : ℕ} (h : surd d∈L) : surd d∈good L := by
  let x : L := ⟨_,h⟩
  have r : x^2=d := by
    apply L.subtype.injective
    rw [map_pow,map_natCast]
    exact surd_sq d
  refine ⟨x,x,rfl,(surd_conj d).symm,fun σ => ?_⟩
  have a : (σ x)^2=(surd d)^2 := by rw [← map_pow,r,map_natCast,surd_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with u|u <;> simp [u]

theorem Kron.adjoin_surd (k : Kron L) (d : ℕ) :
    ∃ M : Subfield ℂ,Kron M ∧ surd d∈M ∧ L≤M := by
  let E := IntermediateField.adjoin L ({surd d}:Set ℂ)
  let M := E.toSubfield
  letI := k.finite
  letI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional (surd_integral L d)
  have h : surd d∈M := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have a : L≤M := fun z v => E.algebraMap_mem ⟨z,v⟩
  refine ⟨M,⟨tower_finite L E,?_⟩,h,a⟩
  intro z hz
  change z∈IntermediateField.adjoin L ({surd d}:Set ℂ) at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x g => rw [Set.mem_singleton_iff] at g;rw [g];exact good_surd h
  | algebraMap x => exact k.good_of_le a x.property
  | add _ _ _ _ u v => exact (good M).add_mem u v
  | inv _ _ u => exact (good M).inv_mem u
  | mul _ _ _ _ u v => exact (good M).mul_mem u v

omit [Fact p.Prime] in
theorem Admissible.surd_mul {I : Type} {u : I → ℂ} (h : Admissible p u) (d : ℕ) :
    Admissible p (fun j => surd d*u j) := by
  obtain ⟨⟨L,k,l⟩,a⟩ := h
  obtain ⟨M,v,s,r⟩ := k.adjoin_surd d
  exact ⟨⟨M,v,fun j => M.mul_mem s (r (l j))⟩,fun j => (surd_integral (D p) d).mul (a j)⟩

end
end Synthesis
#print axioms Synthesis.good_surd
#print axioms Synthesis.Admissible.surd_mul
