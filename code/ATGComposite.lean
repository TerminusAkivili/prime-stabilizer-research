import GeoCorrelation
import PaperComposite
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open RankTransfer Fidelity AbelPauli
variable {Ω : Type} [Nonempty Ω] (S : Ω → Ordinary) {d : ℕ}

include S in
theorem exact_abelian (hd : 2≤d) {I : Type} [Fintype I]
    {V : I → Type} [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)]
    (h : ∀ i,∀ x:V i,d • x=0) (u : ∀ i,V i → ℂ) (hu : ∀ i,mass (u i)=1) :
    (2:ℝ)^((nonfree u:ℝ)/(200*parts d*topCopies d)) ≤ AbelPauli.rank (joint u) :=
  planar_exact_products (systems S) hd h u hu

/-- In particular the dimensions may be powers of two. No binary
premise or Gaussian code formula occurs in this statement. -/
theorem abelian_products (h : AngleLaw S) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧
      ∀ (I : Type) [Fintype I] (V : I → Type) [∀ i,AddCommGroup (V i)] [∀ i,Fintype (V i)],
      (∀ i,∀ x:V i,d • x=0) → ∀ u : ∀ i,V i → ℂ, (∀ i,mass (u i)=1) →
      (∀ v : (∀ i,V i) → ℂ, v≠0 →
        Weyl.fidelity (joint u) v ≤ AbelPauli.rank v * exp (-(c*∑ i,AbelPauli.dist (u i)))) ∧
      (∀ ε : ℝ, 0≤ε → ε<1 →
        (∀ v : (∀ i,V i) → ℂ, distanceSq (joint u) v ≤ ε^2 →
          (1-ε^2)*exp (c*∑ i,AbelPauli.dist (u i)) ≤ AbelPauli.rank v) ∧
        (1-ε^2)*exp (c*∑ i,AbelPauli.dist (u i)) ≤ AbelPauli.approxRank ε (joint u)) :=
  planar_approx_products (systems S) (correlation h) hd

end
end Planar.Geometry
#print axioms Planar.Geometry.exact_abelian
#print axioms Planar.Geometry.abelian_products
