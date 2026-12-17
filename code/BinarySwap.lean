import BinaryPair
open Finset RankTransfer AbelPauli ComplexConjugate
open scoped Classical BigOperators
namespace Binary
noncomputable section
local notation "B" => ZMod 2
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)
variable {X Y Z : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] [AddCommGroup Z] [Fintype Z] {f g : X → ℂ}
open Planar FlatAnchor
open CubicBound (Samples poly)
variable {n k h m b : ℕ} {I L : Type} [Fintype I] [Fintype L]

open Real
theorem unit_swap {t : B} (a : special t) : shearMap t=Equiv.prodComm B B := by
  have z : t=1 := a.elim id (fun g => g.trans (by decide))
  subst t
  ext x : 1
  exact (show ∀ x : B×B,PrimeWitness.shear 1 x=(x.2,x.1) from by decide) x

theorem allowed {u : Corner} (r : FourChart u) (h m : ℕ) :
    (Design.byDiff B h m).allowed u r (swapSaving u (dim B)) := by
  intro c k _ i hi
  have z : special (dot (c i).1 k) := (mem_filter.mp hi).2
  have e : (Design.byDiff B h m).tile c k i=Equiv.prodComm B B := unit_swap z
  rw [e]
  exact price_swap r B

theorem probability :
    (𝔼 a : B, if special a then (1:ℝ) else 0) = 1/2 := by
  have e (a : B) : (if special a then (1:ℝ) else 0)=(if a=1 then 1 else 0) := by
    simp [special,show (-1:B)=1 by decide]
  rw [Fintype.expect_eq_sum_div_card]
  simp [e,ZMod.card]

theorem law : (Design.byDiff B h m).Law (1/2) := by
  intro k hk
  have t : k≠0 := (mem_erase.mp hk).1
  change BinLaw m (1/2) (fun c : Planar.Code B h m => (shears c k).card)
  apply independent
  have e := uniform_row t (fun a b => if special (a-b) then (1:ℝ) else 0)
  simp only [eval_diff,sub_zero] at e
  rw [e,expect_comm]
  have step (b : B) : (𝔼 a, if special (a-b) then (1:ℝ) else 0) = 1/2 :=
    (Fintype.expect_equiv (Equiv.subRight b) _ _ (fun _ => rfl)).trans probability
  simp only [step,Fintype.expect_const]

end
end Binary
#print axioms Binary.unit_swap
#print axioms Binary.allowed
#print axioms Binary.law
