import SynthKron
import Mathlib.RingTheory.Trace.Basic
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

namespace Kron

variable (k : Kron L)

def bar (x : L) : L := ⟨_,k.star x.property⟩

theorem bar_invol (x : L) : k.bar (k.bar x)=x :=
  Subtype.ext (starRingEnd_self_apply x.val)

theorem bar_mul (x y : L) : k.bar (x*y)=k.bar x*k.bar y :=
  Subtype.ext (map_mul (starRingEnd ℂ) _ _)

def tr (x : L) : L →ₗ[ℚ] ℚ :=
  (Algebra.trace ℚ L).comp (LinearMap.mulLeft ℚ (k.bar x))

theorem tr_sum (x y : L) [FiniteDimensional ℚ L] :
    (k.tr x y:ℂ) = ∑ σ : L →ₐ[ℚ] ℂ, conj (σ x)*σ y := by
  change algebraMap ℚ ℂ (Algebra.trace ℚ L (k.bar x*y))=_
  rw [trace_eq_sum_embeddings]
  apply sum_congr rfl;intro σ _
  rw [map_mul]
  exact congrArg (· * σ y) (good_apply (k.compatible x.property) σ.toRingHom
    (x:=x) (y:=k.bar x) rfl rfl)

theorem tr_symm (x y : L) : k.tr x y=k.tr y x := by
  letI := k.finite
  apply Rat.cast_injective (α:=ℂ)
  calc
    _ = conj (k.tr x y:ℂ) := (map_ratCast _ _).symm
    _ = _ := by
      rw [tr_sum,tr_sum,map_sum]
      exact sum_congr rfl fun _ _ => by rw [map_mul,starRingEnd_self_apply,mul_comm]

theorem tr_pos (x : L) (h : x≠0) : 0<k.tr x x := by
  letI := k.finite
  let f : L →ₐ[ℚ] ℂ :=
    { __ := L.subtype
      commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
        (L.subtype.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ)) r }
  have e : (k.tr x x:ℝ)=∑ σ : L →ₐ[ℚ] ℂ, ‖σ x‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_ratCast,tr_sum,Complex.ofReal_sum,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self]
  apply (Rat.cast_pos (K:=ℝ)).mp
  rw [e]
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨f,mem_univ _,
    pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff f f.injective).mpr h)) _⟩

theorem tr_adj (x y a : L) : k.tr x (a*y) = k.tr y (k.bar a*x) := by
  rw [tr_symm k y]
  change Algebra.trace ℚ L (k.bar x*(a*y)) = Algebra.trace ℚ L (k.bar (k.bar a*x)*y)
  rw [k.bar_mul,k.bar_invol,mul_comm a (k.bar x),mul_assoc]

end Kron

end
end Synthesis
#print axioms Synthesis.Kron.tr_symm
#print axioms Synthesis.Kron.tr_pos
#print axioms Synthesis.Kron.tr_adj
