import SpecPID
import Mathlib.RingTheory.Localization.Integral
open Finset Module ComplexConjugate
open scoped Classical BigOperators
namespace Synthesis
noncomputable section
variable {p n k : ℕ} [Fact p.Prime] {z w : ℂ} {L : Subfield ℂ} {R : Subring ℂ}

theorem localization (p : ℕ) [Fact p.Prime] : IsLocalization.Away (p:ℤ) (D p) := by
  apply IsLocalization.Away.mk
  · simpa using Spectral.prime_unit p
  · intro s;obtain ⟨n,a,e⟩ := Spectral.den s
    exact ⟨n,a,by simpa using e⟩
  intro a b h
  have d : a=b := Int.cast_injective (show (a:D p)=(b:D p) from h)
  exact ⟨0,by rw [d]⟩

theorem localized_integral (p : ℕ) [Fact p.Prime] (z : ℂ) :
    IsIntegral (D p) z ↔ ∃ n : ℕ,IsIntegral ℤ ((p:ℂ)^n*z) := by
  letI := localization p
  constructor
  · intro b
    obtain ⟨⟨_,n,rfl⟩,h⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (p:ℤ)) z b
    exact ⟨n,by simpa [Submonoid.smul_def,zsmul_eq_mul] using h⟩
  rintro ⟨n,h⟩
  have e : IsIntegral (D p) (p:ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv]
    exact isIntegral_algebraMap (R:=D p) (A:=ℂ) (x:=⟨_,(locality p).inv⟩)
  have v := (e.pow n).mul (h.tower_top (A:=D p))
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n
    (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℂ)≠0))] at v

theorem integral_conj (h : IsIntegral (D p) z) : IsIntegral (D p) (conj z) := by
  rw [localized_integral] at h ⊢
  obtain ⟨n,g⟩ := h
  have k : IsIntegral ℤ (conj ((p:ℂ)^n*z)) := g.map (Complex.conjAe.restrictScalars ℤ)
  exact ⟨n,by simpa only [map_mul,map_pow,map_natCast] using k⟩

end
end Synthesis
#print axioms Synthesis.localization
#print axioms Synthesis.localized_integral
#print axioms Synthesis.integral_conj
