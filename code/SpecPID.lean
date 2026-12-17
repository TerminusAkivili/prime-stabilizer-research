import SynthLinear
import SynthLocal
import Mathlib.LinearAlgebra.FreeModule.PID
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}
open Matrix
namespace Spectral
variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    {I J : Type} [Fintype I] [Fintype J] {A : Matrix N N ℂ} {B : Matrix M N ℂ}

theorem prime_unit (p : ℕ) [Fact p.Prime] : IsUnit (p : D p) := by
  refine IsUnit.of_mul_eq_one (⟨_,(locality p).inv⟩:D p) (Subtype.ext ?_)
  change ((p:D p):ℝ) * (p:ℝ)⁻¹ = 1
  rw [Subring.coe_natCast,mul_inv_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero)]

theorem den (u : D p) : ∃ (n : ℕ) (a : ℤ),u*(p:D p)^n=a := by
  obtain ⟨n,a,e⟩ := (locality p).den _ u.property
  exact ⟨n,a,Subtype.ext (by simpa using e)⟩

instance principal (p : ℕ) [Fact p.Prime] : IsPrincipalIdealRing (D p) := by
  refine ⟨fun S => ?_⟩
  let f := Int.castRingHom (D p)
  let J := S.comap f
  let a := Submodule.IsPrincipal.generator J
  refine ⟨f a,le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_comap.mp (Submodule.IsPrincipal.generator_mem J))))⟩
  intro x h
  obtain ⟨n,b,e⟩ := den x
  have u : b ∈ J := Ideal.mem_comap.mpr (by
    change (b:D p)∈S;rw [← e];exact Ideal.mul_mem_right _ _ h)
  have v : f a ∣ f b := map_dvd f ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mp u)
  change f a ∣ (b:D p) at v
  rw [← e,((prime_unit p).pow n).dvd_mul_right] at v
  exact Ideal.mem_span_singleton.mpr v

theorem D_map (u : D p) (f : D p →+* ℂ) : f u=(u.val:ℂ) := by
  obtain ⟨n,b,e⟩ := den u
  have v := congrArg f e
  have w := congrArg (algebraMap (D p) ℂ) e
  rw [map_mul,map_pow,map_natCast,map_intCast] at v w
  exact mul_right_cancel₀ (pow_ne_zero n (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℂ)≠0))
    (v.trans w.symm)

end Spectral

end
end Synthesis
#print axioms Synthesis.Spectral.prime_unit
#print axioms Synthesis.Spectral.principal
#print axioms Synthesis.Spectral.D_map
