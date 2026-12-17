import GeoSum
import GeoLabel
open Finset Real MeasureTheory
open scoped Classical
namespace Planar.Geometry
noncomputable section

open Board
variable {X Y Z W : Type} {P : Board X} {Q : Board Y} {R : Board Z}

theorem Board.Local.substitute {U : Board W} {k : X → Y → ℂ}
    (hk : P.Local Q k) {x : Z → X} {y : W → Y}
    (hx : P.Follows R x) (hy : Q.Follows U y) :
    R.Local U (fun z w => k (x z) (y w)) := by
  induction hk with
  | atPoint z h =>
    exact .atPoint z (fun _ _ _ _ a b => h _ _ _ _ (hx z _ _ a) (hy z _ _ b))
  | mul _ _ i j => exact i.mul j

theorem Board.Local.matching {x : X → Z} {y : Y → Z}
    (hx : R.Follows P x) (hy : R.Follows Q y) :
    P.Local Q (fun a b => if x a = y b then 1 else 0) :=
  (Follows.select (P:=R) (Q:=R) (u:=id) (fun _ _ _ h => h)).substitute hx hy

theorem Board.Local.close {x y : X → Z} (hx : R.Follows P x) (hy : R.Follows P y) :
    P.Local Q (fun a _ => if x a = y a then 1 else 0) := by
  let k (z : Point) (u : X) (_ : Y) : ℂ := if R.agree z (x u) (y u) then 1 else 0
  have e : (fun u (_ : Y) => if x u=y u then (1:ℂ) else 0) =
      fun u v => ∏ z ∈ R.sites, k z u v := by
    funext u v
    split_ifs with h
    · refine (prod_eq_one fun z _ => if_pos ?_).symm
      rw [h]
      exact (R.equiv z).refl _
    · have m : ∃ z ∈ R.sites, ¬R.agree z (x u) (y u) := by
        by_contra! hf
        exact h (R.separate hf)
      obtain ⟨z,hz,h'⟩ := m
      exact (prod_eq_zero hz (show k z u v = 0 from if_neg h')).symm
  rw [e]
  apply Local.product
  intro z
  apply Local.atPoint z
  intro u u' v v' h _
  have l := R.equiv z
  have a := hx z _ _ h
  have b := hy z _ _ h
  have m : R.agree z (x u) (y u) ↔ R.agree z (x u') (y u') :=
    ⟨fun w => l.trans (l.symm a) (l.trans w b),
     fun w => l.trans a (l.trans w (l.symm b))⟩
  simp only [k,m]

namespace Ordinary
variable (S : Ordinary) [Fintype X]

/-- Contract both old copies at their respective sites. Only the
second ends of the diagonal wires survive. -/
theorem transfer (P Q : Board X) (f : X → ℂ) :
    S.val Q f ≤ S.val P f * S.val (P.join Q) (link X) := by
  let R := P.join (P.join Q)
  have a : P.Follows R Prod.fst := fun _ _ _ h => h.1
  have b : P.Follows R (fun v => v.2.1) := fun _ _ _ h => h.2.1
  have c : Q.Follows R (fun v => v.2.2) := fun _ _ _ h => h.2.2
  have d : Q.Follows Q id := fun _ _ _ h => h
  rw [← S.tensor]
  refine le_trans (le_of_eq ?_) (S.restrict R Q _ _ ((Local.close a b).mul (Local.matching c d)))
  congr 1
  funext x
  simp [Fintype.sum_prod_type,external,link,ite_mul,mul_ite]

theorem one_site (x : Point) (f : X → ℂ) : S.val (node x) f ≤ 1 := by
  by_cases h : f=0
  · rw [h,S.zero]
    exact zero_le_one
  · exact (S.simple _ _ h).le

end Ordinary

end
end Planar.Geometry
#print axioms Planar.Geometry.Ordinary.transfer
