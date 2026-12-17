import SynthIndependent
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

def xyi (x y : ℝ) : ℂ := x+Complex.I*y
abbrev generated (z : ℂ) := IntermediateField.adjoin Alg ({z}:Set ℂ)

theorem algContains (p : ℕ) [Fact p.Prime] : K p ≤ Alg := by
  intro z h
  exact mem_algebraicClosure_iff.mpr ((algebraic_base p z).mp
    (isAlgebraic_algebraMap (A:=ℂ) (⟨z,h⟩ : K p)))

theorem Independent.complexify {x y : ℝ} (h : Independent x y) :
    Independent x (xyi x y) := by
  refine ⟨h.1,fun q => h.2 ?_⟩
  have a : IsAlgebraic (generated x) (x:ℂ) :=
    isAlgebraic_algebraMap (A:=ℂ)
      (⟨_,IntermediateField.mem_adjoin_simple_self Alg (x:ℂ)⟩ : generated x)
  have b : Complex.I∈generated x := (generated x).algebraMap_mem
    (⟨_,algContains 2 (root_K 2)⟩ : Alg)
  have i : IsAlgebraic (generated x) Complex.I :=
    isAlgebraic_algebraMap (A:=ℂ) (⟨_,b⟩ : generated x)
  have e : (y:ℂ)=(x-xyi x y)*Complex.I := by
    unfold xyi;linear_combination (y:ℂ)*Complex.I_sq
  rw [e]
  exact (a.sub q).mul i

theorem Independent.obstruction {x y : ℝ} (h : Independent x y) :
    conj (xyi x y)∉generated (xyi x y) := by
  intro k
  let A := generated (xyi x y)
  have a : xyi x y∈A := IntermediateField.mem_adjoin_simple_self _ _
  have b : (x:ℂ)∈A := by
    have e : (x:ℂ)=(xyi x y+conj (xyi x y))/2 := by
      simp [xyi];ring
    rw [e];exact A.div_mem (A.add_mem a k) (by simp)
  exact h.complexify.symmetric.2 (isAlgebraic_algebraMap (A:=ℂ) (⟨_,b⟩ : A))

theorem Independent.transcendental {x y : ℝ} (h : Independent x y) :
    Transcendental ℚ (xyi x y) := by
  intro k
  have a : xyi x y∈Alg := mem_algebraicClosure_iff.mpr k
  exact h.complexify.symmetric.1 (isAlgebraic_algebraMap (A:=ℂ) (⟨_,a⟩ : Alg))

end
end Synthesis
#print axioms Synthesis.Independent.complexify
#print axioms Synthesis.Independent.obstruction
#print axioms Synthesis.Independent.transcendental
