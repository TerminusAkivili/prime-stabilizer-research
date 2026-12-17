import BinaryRules
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}

namespace Stab

theorem delta [DecidableEq Y] {a b : X → Y} (h : Gauss.Aff a) (k : Gauss.Aff b) :
    Stab (fun x => if a x=b x then 1 else 0) := by
  have e : Gauss.Aff (fun x => a x-b x) := by
    intro x y;dsimp only;rw [h,k];abel
  have w : Stab (point (0:Y)) := Or.inr (ray_point 0)
  have g : (fun x => if a x=b x then (1:ℂ) else 0)=(fun x => point 0 (a x-b x)) := by
    funext x;by_cases t : a x=b x <;> simp [t,point,sub_eq_zero]
  rw [g];exact w.pull e

/-- Vanishing third differences. The midpoint test degenerates in characteristic two. -/
theorem phase {q : X → B}
    (h : ∀ x y z,q (x+(y+z))-q (x+y)-q (x+z)-q (y+z)+q x+q y+q z-q 0=0) :
    Stab (fun x => χ (q x)) := by
  let L (x : X) : X →+ B := {
    toFun y := q (x+y)-q x-q y+q 0
    map_zero' := by rw [add_zero,sub_self,zero_sub,neg_add_cancel]
    map_add' y z := by linear_combination h x y z }
  have r : Stab (fun x => χ (q x-q 0)) := Or.inr
    (quad_ray χ (fun x => q x-q 0) L fun x y => by simp [L];ring)
  have g : (fun x => χ (q x))=(fun _ : X => χ (q 0))*(fun x => χ (q x-q 0)) := by
    funext x;rw [Pi.mul_apply,← AddChar.map_add_eq_mul,add_sub_cancel]
  rw [g]
  exact (const _).mul r
end Stab

open CubicBound FlatAnchor
variable {m k n : ℕ}

theorem translation (w : Samples 2 n) (v : Samples 2 n → ℂ) (hv : v∈dict _) :
    translate χ poly w v∈dict _ := by
  have a : Stab (fun x => v (x-w)) := (show Stab v from hv).pull
    (a:=fun x => x-w) (by intro x y;dsimp only;rw [zero_sub];abel)
  refine Stab.mul (f:=fun x => χ (derivative w x)) ?_ a
  apply Stab.phase
  intro x y z
  simp only [derivative,poly,← sum_sub_distrib,← sum_add_distrib]
  conv_rhs => rw [← sum_const_zero (s:=(univ:Finset (Fin n))) (M:=B)]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.zero_apply,Pi.sub_apply]
  ring

theorem scales (c : ℂ) (v : Samples 2 n → ℂ) (hv : v∈dict _) :
    c • v∈dict _ := (show Stab v from hv).scale c

theorem price_weight (a : Unit) : Stab ((Planar.shearPaths 2).weight a) := by
  change Stab (fun z : Planar.Site B × B =>
    ((if z.1.2.1.1+z.1.2.1.2=z.1.2.2.1+z.1.2.2.2 then (1:ℂ) else 0) *
      ((2:ℕ):ℂ)⁻¹) * χ (z.1.2.2.1*z.2-z.1.2.1.1*z.2))
  apply Stab.mul
  · apply Stab.mul _ (Stab.const _)
    apply Stab.delta <;> intro x y <;> simp <;> ring
  apply Stab.phase
  intro x y z;simp;ring

end
end Binary
#print axioms Binary.Stab.phase
#print axioms Binary.translation
#print axioms Binary.price_weight
