import Deterministic
open Polynomial Finset

namespace Deterministic
noncomputable section
variable (D : Type) [CommRing D] [Algebra D ℂ]

/-- A reciprocal integral over a subring must already come from
    the subring. This direction does not require integral closure. -/
theorem reciprocal (n : ℕ) (hn : 0 < n) (h : IsIntegral D ((n:ℂ)⁻¹)) :
    ∃ a : D, (n:ℂ)*algebraMap D ℂ a=1 := by
  obtain ⟨q,hq,e⟩ := h
  change aeval ((n:ℂ)⁻¹) q = 0 at e
  rw [aeval_eq_sum_range,sum_range_succ,hq.coeff_natDegree,one_smul] at e
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let d := q.natDegree
  let b (i : ℕ) := q.coeff i * (n:D)^(d-(i+1))
  have v : (n:ℂ)^d * (∑ i ∈ range d, q.coeff i • ((n:ℂ)⁻¹)^i) =
      (n:ℂ) * algebraMap D ℂ (∑ i ∈ range d, b i) := by
    rw [map_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have degree : d = i+1+(d-(i+1)) := by have := mem_range.mp hi; omega
    dsimp only [b]
    rw [Algebra.smul_def,map_mul,map_pow,map_natCast,inv_pow]
    nth_rw 1 [degree]
    rw [pow_add,pow_succ]
    field_simp
  refine ⟨-(∑ i ∈ range d, b i),?_⟩
  rw [map_neg,mul_neg,← v]
  have z := congrArg (fun r : ℂ => (n:ℂ)^d * r) e
  change (n:ℂ)^d * ((∑ i ∈ range d, q.coeff i • ((n:ℂ)⁻¹)^i)+((n:ℂ)⁻¹)^d) =
    (n:ℂ)^d * 0 at z
  rw [mul_add,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ nz),mul_zero] at z
  exact neg_eq_of_add_eq_zero_right z

theorem denominator (p n : ℕ) (hp : p.Prime) (hn : 0 < n)
    (locality : ∀ a : D, ∃ (k : ℕ) (m : ℤ), algebraMap D ℂ a * (p:ℂ)^k = m)
    (h : IsIntegral D ((n:ℂ)⁻¹)) : ∃ k : ℕ, n=p^k := by
  obtain ⟨a,ha⟩ := reciprocal D n hn h
  obtain ⟨k,m,hm⟩ := locality a
  have eq : (p:ℂ)^k = n*(m:ℂ) := by rw [← hm,← mul_assoc,ha,one_mul]
  have div : n ∣ p^k := Int.natCast_dvd_natCast.mp ⟨m,by exact_mod_cast eq⟩
  obtain ⟨l,_,e⟩ := (Nat.dvd_prime_pow hp).mp div
  exact ⟨l,e⟩

theorem deterministic_entry (R : Type) [CommRing R] [Algebra D R]
    [Algebra R ℂ] [IsScalarTower D R ℂ] [Module.Finite D R]
    {ι κ : Type} [Fintype ι] (c : ι → ℂ) (hc : c ≠ 0)
    (v : κ → ℂ) (h : ProductReturn R c v) (a : κ × κ)
    (p n : ℕ) (hp : p.Prime) (hn : 0 < n)
    (locality : ∀ z : D, ∃ (k : ℕ) (m : ℤ), algebraMap D ℂ z * (p:ℂ)^k = m)
    (entry : density v a = (n:ℂ)⁻¹) : ∃ k, n=p^k := by
  have integ := product_integral D R c hc v h a
  rw [entry] at integ
  exact denominator D p n hp hn locality integ

end
end Deterministic
#print axioms Deterministic.deterministic_entry
