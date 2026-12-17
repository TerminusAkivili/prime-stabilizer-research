import GeoBoard
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z I : Type}

def diagonal (I X : Type) (x : I → X) : ℂ :=
  if ∀ i j, x i=x j then 1 else 0

def external {X Y : Type} (T : X → ℂ) (U : Y → ℂ) : X × Y → ℂ :=
  fun x => T x.1 * U x.2

def bundled (P : Board X) (I : Type) : Board (X × (↥P.sites → I)) :=
  P.join (.each (fun z => .node z.val))

def blocks (P : Board X) [Fintype I] (f : I → X → ℂ) :
    X × (↥P.sites → I) → ℂ :=
  fun x => ∑ i, if x.2 = (fun _ => i) then f i x.1 else 0

/-- Unscaled exponential of a compatible ordinary system on the plane.
At a set of width W > 0 its spectral functional is value^(1/W).
The last rule is block additivity, before forgetting the block names. -/
structure Ordinary where
  val : {X : Type} → [Fintype X] → Board X → (X → ℂ) → ℝ
  nonneg : ∀ {X : Type} [Fintype X] (P : Board X) (f : X → ℂ), 0 ≤ val P f
  zero : ∀ {X : Type} [Fintype X] (P : Board X), val P 0 = 0
  simple : ∀ {X : Type} [Fintype X] (x : Point) (f : X → ℂ), f ≠ 0 → val (.node x) f = 1
  restrict : ∀ {X Y : Type} [Fintype X] [Fintype Y] (P : Board X) (Q : Board Y)
    (f : X → ℂ) (K : X → Y → ℂ), P.Local Q K →
    val Q (fun y => ∑ x, K x y*f x) ≤ val P f
  tensor : ∀ {X Y : Type} [Fintype X] [Fintype Y] (P : Board X) (Q : Board Y)
    (f : X → ℂ) (g : Y → ℂ), val (P.join Q) (external f g) = val P f * val Q g
  label : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → Point)
    (X : Type) [Fintype X] [Nonempty X],
    val (.each fun i => .node (p i)) (diagonal I X) = exp (width (univ.image p)*dim X)
  directSum : ∀ {X I : Type} [Fintype X] [Fintype I] (P : Board X) (f : I → X → ℂ),
    0 < width P.sites →
    val (bundled P I) (blocks P f) ^ (1/width P.sites) =
      ∑ i, val P (f i) ^ (1/width P.sites)

namespace Ordinary
variable (S : Ordinary) [Fintype X] [Fintype Y] {P : Board X} {Q : Board Y}

theorem pull (f : X → ℂ) (u : Y → X) (k : Y → ℂ) (h : P.Follows Q u)
    (hk : P.Local Q (fun _ y => k y)) :
    S.val Q (fun y => k y*f (u y)) ≤ S.val P f := by
  refine le_trans (le_of_eq ?_) (S.restrict P Q f _ (hk.mul h.select))
  congr 1
  funext y
  simp [mul_ite,ite_mul]

theorem relabel (f : X → ℂ) {u : Y → X} {v : X → Y} (h : P.Follows Q u)
    (h' : Q.Follows P v) (e : Function.RightInverse v u) :
    S.val Q (fun y => f (u y)) = S.val P f := by
  apply le_antisymm
  · simpa only [one_mul] using S.pull f _ _ h (.constant 1)
  · have g := S.pull (fun y => f (u y)) _ _ h' (.constant 1)
    simpa only [one_mul,show ∀ x, u (v x) = x from e] using g

theorem price_lower (P : Board X) (f : X → ℂ) (h : f ≠ 0) : 1 ≤ S.val P f := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := Function.ne_iff.mp h
  have a : P.Follows (.node 0 : Board Unit) (fun _ => x) :=
    fun z _ _ _ => (P.equiv z).refl _
  have e := S.pull f _ _ a (.constant 1)
  rw [S.simple _ _ (by intro k; exact hx (by simpa using congrFun k ()))] at e
  exact e

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.relabel
#print axioms Planar.Geometry.Ordinary.price_lower
