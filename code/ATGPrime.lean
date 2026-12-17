import GeoCorrelation
import PaperPrime
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open RankTransfer Fidelity RegisterPath Postselect
variable {Ω : Type} [Nonempty Ω] (S : Ω → Ordinary)
  {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Theorem 1.1. No hypothesis on graph prices or on any extracted
block. All constants precede the quantifiers over register sizes. -/
theorem prime_products (h : AngleLaw S) (odd : (2:ZMod p) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (I : Type) [Fintype I] (V : I → Type) [∀ i, AddCommGroup (V i)]
        [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)] (u : ∀ i, V i → ℂ),
      (∀ i, mass (u i)=1) →
      (∀ v : ((i : I) → V i) → ℂ, v ≠ 0 →
        Weyl.fidelity (joint u) v ≤ (Weyl.rank p v:ℝ) * exp (-(c*∑ i, Weyl.distance p (u i)))) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
        (1-ε^2)*exp (c*∑ i, Weyl.distance p (u i)) ≤ Weyl.approxRank p ε (joint u)) :=
  pure_products (systems S) (correlation h) odd

/-- The two rates in Theorem 1.2 have different hypotheses. -/
theorem cubic_upper (h : AngleLaw S) (g : ∀ i, CodeFormula (S i)) (odd : (2:ZMod p)≠0)
    (v : (Fin n → Triple p) → ℂ) (hv : v ≠ 0) :
    Weyl.fidelity (copies n (cubicUnit p)) v ≤
      Weyl.rank p v * (2:ℝ)^(-(approxBits p*n)) :=
  cubic_fidelity (systems S) (correlation h) (codes g _) odd _ v hv

theorem cubic_lower (g : ∀ i, CodeFormula (S i)) (odd : (2:ZMod p)≠0) (n : ℕ) :
    (2:ℝ)^(n*exactBits p) ≤ Weyl.rank p (copies n (cubicUnit p)) :=
  exact_rank (systems S) (codes g _) odd n

theorem cubic_three_upper (h : AngleLaw S) (g : ∀ i, CodeFormula (S i))
    (v : (Fin n → Triple 3) → ℂ) (hv : v ≠ 0) :
    Weyl.fidelity (copies n (cubicUnit 3)) v ≤ Weyl.rank 3 v * (2:ℝ)^(-((7:ℝ)/1000*n)) :=
  cubic_three (systems S) (correlation h) (codes g _) v hv

theorem exact_blocks (g : ∀ i, CodeFormula (S i)) (odd : (2:ZMod p)≠0)
    {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] [∀ i, Fintype (V i)]
    (u : ∀ i, V i → ℂ) (hu : ∀ i, mass (u i)=1) :
    (2:ℝ)^((Weyl.magicCount p u:ℝ)/count p*exactBits p) ≤ Weyl.rank p (joint u) :=
  exact_products (systems S) (codes g _) odd u hu

theorem strange_lower (h : AngleLaw S) (g : ∀ i, CodeFormula (S i))
    (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (he : ε < 1) :
    (1-ε^2)*(2:ℝ)^((874:ℝ)/1000000*n) ≤ Weyl.approxRank 3 ε (copies n Qutrit.strange) :=
  Qutrit.strange_rank (systems S) (correlation h) (codes g _) n ε hε he

include S in
theorem exact_residue (odd : (2:ZMod p)≠0) (n : ℕ) :
    (2:ℝ)^((n:ℝ)/100) ≤ Weyl.rank p (copies n (cubicUnit p)) :=
  residue_rank (systems S) odd n

theorem approx_residue (h : AngleLaw S) (odd : (2:ZMod p)≠0)
    (v : (Fin n → Triple p) → ℂ) (hv : v ≠ 0) :
    Weyl.fidelity (copies n (cubicUnit p)) v ≤
      Weyl.rank p v * (2:ℝ)^(-((22:ℝ)/10000*n)) :=
  residue_fidelity (systems S) (correlation h) odd v hv

end
end Planar.Geometry
#print axioms Planar.Geometry.prime_products
#print axioms Planar.Geometry.cubic_upper
#print axioms Planar.Geometry.cubic_lower
#print axioms Planar.Geometry.cubic_three_upper
#print axioms Planar.Geometry.exact_blocks
#print axioms Planar.Geometry.strange_lower
#print axioms Planar.Geometry.exact_residue
#print axioms Planar.Geometry.approx_residue
