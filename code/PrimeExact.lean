import PrimeExactMap
import PrimeMain

open Finset Real RankTransfer Fidelity Weyl RegisterPath Postselect
open scoped Classical
namespace Planar
noncomputable section
variable {p n : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
local notation "F" => ZMod p
variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)] {δ : ℝ}

theorem exact_from_cubics (odd : (2:F)≠0) (h : ∀ n, ExactCubic p n δ)
    (u : ∀ i, V i → ℂ) (hu : ∀ i, mass (u i)=1) :
    exp ((magicCount p u:ℝ)/count p*δ) ≤ rank p (joint u) := by
  obtain ⟨K,hg,e⟩ := product_map odd u hu
  have hh := decomposition_copies _ (count p) _ (Fidelity.ordered p _)
    _ (of_rays (rank_spec odd (joint u)) odd)
  have t := apply_map hg hh
  rw [e] at t
  have r := exact_anchor odd (h _) t
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at r
  have hk := count_pos (p:=p) (by
    intro k; subst p; exact odd (by simpa using (CharP.cast_eq_zero (ZMod 2) 2)))
  apply le_of_pow_le_pow_left₀ hk.ne' (Nat.cast_nonneg _)
  rw [← exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact r

/-- Corollary 1.4. No wire correlation is used. -/
theorem exact_products (graph : Graphs S p) (odd : (2:F)≠0)
    (u : ∀ i, V i → ℂ) (hu : ∀ i, mass (u i)=1) :
    (2:ℝ)^((magicCount p u:ℝ)/count p*exactBits p) ≤ rank p (joint u) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm (log 2),mul_assoc]
  exact exact_from_cubics odd (fun _ => cubic_exact S graph odd) u hu

def cubicUnit (p : ℕ) [Fact p.Prime] := normal (Triple p) • (cubic (p:=p))

theorem cubic_mass (p : ℕ) [Fact p.Prime] : mass (cubic (p:=p)) = Fintype.card (Triple p) := by
  simp [mass,cubic]

theorem unit_cubic (p : ℕ) [Fact p.Prime] : mass (cubicUnit p)=1 := by
  rw [cubicUnit,mass_scale,cubic_mass,normal_sq]

theorem copies_unit (p n : ℕ) [Fact p.Prime] :
    copies n (cubicUnit p) = normal (Triple p)^n • copies n (cubic (p:=p)) := by
  funext x
  simp [cubicUnit,copies,Finset.prod_mul_distrib]

theorem normalized_cubic (odd : (2:F)≠0)
    (h : ∀ n, 0 < n → CubicEstimate p n δ) (n : ℕ) :
    Bound p (copies n (cubicUnit p)) (exp (-(n*δ))) := by
  have e := (Fidelity.anchor odd h n).scale (normal (Triple p)^n)
  rw [price,cubic_mass,norm_pow,← pow_mul,mul_comm n 2,pow_mul,← mul_pow,← mul_assoc,
    normal_sq,one_mul,← exp_nat_mul,mul_neg] at e
  rw [copies_unit]
  exact e

theorem cubic_fidelity (corr : WireCorrelation (rectangles S)) (graph : Graphs S p)
    (odd : (2:F)≠0) (n : ℕ) (v : (Fin n → Triple p) → ℂ) (hv : v≠0) :
    fidelity (copies n (cubicUnit p)) v ≤ rank p v * (2:ℝ)^(-(approxBits p*n)) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  convert bound_fidelity odd
    (normalized_cubic odd (fun _ hn => cubic_phase S corr graph odd hn) n) v hv using 3
  ring

theorem exact_rank (graph : Graphs S p) (odd : (2:F)≠0) (n : ℕ) :
    (2:ℝ)^(n*exactBits p) ≤ rank p (copies n (cubicUnit p)) := by
  have h := exact_anchor odd (cubic_exact S graph odd)
    (of_rays (rank_spec odd (copies n (cubic (p:=p)))) odd)
  rw [Fintype.card_fin] at h
  rw [copies_unit,normalized_rank odd (pow_ne_zero _ (normal_ne _)),
    rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm (log 2),mul_assoc]
  exact h

end
end Planar
#print axioms Planar.exact_products
#print axioms Planar.cubic_fidelity
#print axioms Planar.exact_rank
