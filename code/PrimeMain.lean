import PrimeAnchor
import PrimeRank

/- The universal product theorem. The arbitrary finite index type
allows the empty family. Each factor has its own finite vector space.
Both minima concern the joint register, so the approximating rays can
entangle all the factors. -/
open Finset Real RankTransfer Fidelity
open scoped Classical
namespace Planar
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Nonempty Ω] (S : Ω → Spectrum)
local notation "F" => ZMod p

def Products (p : ℕ) [Fact p.Prime] :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (I : Type) [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)]
      [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)] (u : ∀ i, V i → ℂ),
    (∀ i, mass (u i)=1) →
    (∀ v : ((i : I) → V i) → ℂ, v ≠ 0 →
      Weyl.fidelity (joint u) v ≤ (Weyl.rank p v:ℝ) * exp (-(c*∑ i, Weyl.distance p (u i)))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (1-ε^2)*exp (c*∑ i, Weyl.distance p (u i)) ≤ Weyl.approxRank p ε (joint u))

theorem from_anchor (odd : (2:F) ≠ 0) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ n, 0 < n → CubicEstimate p n δ) : Products p := by
  obtain ⟨c,hc,u⟩ := Weyl.product_rate odd hd
  refine ⟨c,hc,?_⟩
  intro I _ V _ _ _ f hf
  have t := (u I V f hf).bound (Fidelity.anchor odd h)
  have e : mass (joint f)=1 := by rw [Weyl.joint_mass]; simp [hf]
  exact ⟨Weyl.bound_fidelity odd t,fun _ hε he => Weyl.bound_approx odd t e hε he⟩

/-- Theorem 1.1. The residue route suffices, so this conclusion
requires the ordinary family and the wire correlation inequality.
In particular it uses no Gaussian code-price assumption. -/
theorem pure_products (corr : WireCorrelation (rectangles S)) (odd : (2:F)≠0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (I : Type) [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)]
        [∀ i, Module F (V i)] [∀ i, Fintype (V i)] (u : ∀ i, V i → ℂ),
      (∀ i, mass (u i)=1) →
      (∀ v : ((i : I) → V i) → ℂ, v ≠ 0 →
        Weyl.fidelity (joint u) v ≤ (Weyl.rank p v:ℝ) * exp (-(c*∑ i, Weyl.distance p (u i)))) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        (1-ε^2)*exp (c*∑ i, Weyl.distance p (u i)) ≤ Weyl.approxRank p ε (joint u)) :=
  from_anchor odd (δ:=22/10000*log 2)
    (mul_pos (by norm_num) (log_pos (by norm_num))) (fun _ hn => uniform_residue S corr odd hn)

end
end Planar
#print axioms Planar.pure_products
#check Planar.pure_products
