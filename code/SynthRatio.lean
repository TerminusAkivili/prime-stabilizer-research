import SynthForm
import SynthEntries
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open RankTransfer
variable {I X : Type} [Fintype I] [Fintype X] {v : I → ℂ} {f : X → ℂ} {i : X}

omit [Fintype X] in
theorem denominators (h : ∀ j,v j∈IntermediateField.adjoin L (Set.range f)) :
    ∃ z : ℂ,z≠0 ∧ ∀ j,z*v j∈Algebra.adjoin L (Set.range f) := by
  let A := Algebra.adjoin L (Set.range f)
  have d (j : I) : ∃ z : ℂ,z∈A ∧ z≠0 ∧ z*v j∈A := by
    obtain ⟨a,u,b,e,g⟩ := IntermediateField.mem_adjoin_iff_div.mp (h j)
    by_cases n : b=0
    · exact ⟨1,A.one_mem,one_ne_zero,by simp [g,n]⟩
    exact ⟨b,e,n,by rw [g,mul_div_cancel₀ a n];exact u⟩
  choose a k n b using d
  refine ⟨∏ i,a i,prod_ne_zero_iff.mpr (fun i _ => n i),fun i => ?_⟩
  rw [← mul_prod_erase _ a (mem_univ i),mul_comm (a i),mul_assoc]
  exact A.mul_mem (A.prod_mem (fun j _ => k j)) (b i)

def ratios (f : X → ℂ) (i : X) := (f i)⁻¹ • f

def sourceField (p : ℕ) [Fact p.Prime] (f : X → ℂ) (i : X) :=
  (IntermediateField.adjoin (K p) (Set.range (ratios f i))).toSubfield

omit [Fintype X] in
theorem source_le (p : ℕ) [Fact p.Prime] (f : X → ℂ) (i : X) :
    K p≤sourceField p f i :=
  fun z e => (IntermediateField.adjoin (K p) (Set.range (ratios f i))).algebraMap_mem ⟨z,e⟩

omit [Fintype X] in
theorem source_over (p : ℕ) [Fact p.Prime] (e : f i≠0) :
    Over (sourceField p f i) f :=
  ⟨_,inv_ne_zero e,fun j => IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩

omit [Fintype X] in
theorem source_minimal (b : K p≤L) (q : Over L f) : sourceField p f i≤L := by
  obtain ⟨z,n,u⟩ := q
  change Subfield.closure _≤L
  apply Subfield.closure_le.mpr
  rintro _ (⟨x,rfl⟩ | ⟨j,rfl⟩)
  · exact b x.property
  · have w := L.div_mem (u j) (u i)
    rw [mul_div_mul_left _ _ n,div_eq_inv_mul] at w
    exact w

theorem homogeneous (e : f i≠0) (h : ∀ j,v j∈sourceField p f i) :
    ∃ (n : ℕ) (z : ℂ) (a : I → (Fin n → X) → ℂ),z≠0 ∧
    (∀ j u,a j u∈K p) ∧ ∀ j,∑ u,a j u*copies n f u=z*v j := by
  have t : ratios f i i=1 := inv_mul_cancel₀ e
  obtain ⟨z,b,g⟩ := denominators (L:=K p) (f:=ratios f i) h
  choose d r using fun j => polynomial_form t (g j)
  let n := univ.sup d
  choose a k m using fun j => (r j).pad t (show d j≤n from le_sup (f:=d) (mem_univ j))
  refine ⟨n, f i ^ n*z,a,mul_ne_zero (pow_ne_zero _ e) b,k,fun j => ?_⟩
  have s (u : Fin n → X) : f i^n*copies n (ratios f i) u=copies n f u := by
    simp [copies,ratios,prod_mul_distrib,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero n e)]
  rw [mul_assoc,← m j,mul_sum]
  exact sum_congr rfl fun u _ => by rw [mul_left_comm (f i^n),s]

end
end Synthesis
#print axioms Synthesis.source_minimal
#print axioms Synthesis.source_over
#print axioms Synthesis.homogeneous
