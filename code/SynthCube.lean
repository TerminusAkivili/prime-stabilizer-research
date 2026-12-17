import SynthRows
import Mathlib.FieldTheory.KummerPolynomial
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

open Polynomial

theorem Kron.real_conjugates (k : Kron L) (x : L) (a : conj x.val=x.val)
    (h : z∈(minpoly ℚ x).rootSet ℂ) : conj z=z := by
  letI := k.finite
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at h
  obtain ⟨σ,rfl⟩ := h
  exact (good_apply (k.compatible x.property) σ.toRingHom (x:=x) (y:=x) rfl a.symm).symm

theorem irreducible_cube : Irreducible (X^3-C (2:ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro q h
  have g : IsIntegral ℤ q := IsIntegral.of_pow (by decide : 0<3)
    (by rw [h];simpa only [map_ofNat] using isIntegral_algebraMap (R:=ℤ) (A:=ℚ) (x:=2))
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral g
  have e : a^3=2 := by simpa only [← map_pow,map_ofNat] using
    (IsFractionRing.injective ℤ ℚ) (show algebraMap ℤ ℚ (a^3)=algebraMap ℤ ℚ 2 by
      rw [map_pow,h,map_ofNat])
  rcases le_or_gt a 1 with b|b
  · have d := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone b
    omega
  have d := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone (show (2:ℤ)≤a by omega)
  omega

def cubeRoot : ℂ := (Real.rpow 2 ((3:ℝ)⁻¹) : ℝ)

@[simp] theorem cube_real : conj cubeRoot=cubeRoot := Complex.conj_ofReal _
@[simp] theorem cube_pow : cubeRoot^3=2 := by
  have e : Real.rpow 2 ((3:ℝ)⁻¹)^3=2 := by
    simpa using Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ)≤2) (by decide : (3:ℕ)≠0)
  rw [cubeRoot,← Complex.ofReal_pow,e,Complex.ofReal_ofNat]

theorem cube_algebraic : IsAlgebraic ℚ cubeRoot :=
  (IsIntegral.of_pow (by decide : 0<3)
    (by rw [cube_pow];simpa only [map_ofNat] using isIntegral_algebraMap (R:=ℚ) (A:=ℂ) (x:=2))).isAlgebraic

theorem cube_excluded (k : Kron L) : cubeRoot∉L := by
  intro h
  let x : L := ⟨_,h⟩
  have b : x^3=2 := by apply L.subtype.injective;rw [map_pow,map_ofNat];exact cube_pow
  have d : X^3-C (2:ℚ) = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic irreducible_cube
      (by simp [b,map_ofNat]) (monic_X_pow_sub_C _ (by decide))
  have v : root 3 ^3=1 := (primitive 3).pow_eq_one
  have e : root 3 * cubeRoot∈(minpoly ℚ x).rootSet ℂ := by
    rw [← d];exact mem_rootSet.mpr ⟨irreducible_cube.ne_zero,by simp [mul_pow,v,map_ofNat]⟩
  have q := k.real_conjugates x cube_real e
  have n : cubeRoot≠0 := fun u => by have t := cube_pow;rw [u] at t;norm_num at t
  rw [map_mul,cube_real,root_dagger] at q
  have b₁ := mul_right_cancel₀ n q
  have a : root 3^2=1 := by
    rw [pow_two];exact (congrArg (· * root 3) b₁.symm).trans
      (inv_mul_cancel₀ ((primitive 3).ne_zero (by decide)))
  exact (primitive 3).ne_one (period_gt 3) (by rw [pow_succ,a,one_mul] at v;exact v)

end
end Synthesis
#print axioms Synthesis.Kron.real_conjugates
#print axioms Synthesis.cube_excluded
#print axioms Synthesis.cube_algebraic
