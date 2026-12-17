import TernaryTask
import TernaryBounds

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

open StrangePhase
open StrangeCubic (Three T U Flat Same)
variable {u u' : T}

open StrangeOrbits (Target)
variable {i j : Target}

def fixedTable (n : ℕ) (q : Aim) : ℝ :=
  match n,q with
  | 4,.any | 4,.ref | 5,.any | 5,.ref => 3/8
  | 6,.any => 41/96
  | 6,.ref => 5/12
  | 6,.pos | 6,.neg => 7/96
  | 6,.phase => 7/48
  | _,_ => 0

def adaptiveTable (n : ℕ) (q : Aim) : ℝ :=
  match n,q with
  | 4,.any | 4,.ref | 5,.any | 5,.ref => 5/8
  | 6,.any | 6,.ref => 83/96
  | 6,.pos | 6,.neg | 6,.phase => 21/32
  | _,_ => 0

set_option maxHeartbeats 650000 in
theorem entries (lo : 1≤n) (hi : n≤6) (q : Aim) :
    chance n (read q (schedules n))=fixedTable n q ∧
    chance n (read q (feedback n))=adaptiveTable n q := by
  interval_cases n <;> cases q <;>
    norm_num [chance,read,schedules,feedback,Pay.zero,fixedTable,adaptiveTable]

/-- Sharp bounds and attainment in the two circuit models. -/
theorem strange_optimal (lo : 1≤n) (hi : n≤6) (q : Aim) :
    IsGreatest (fixedChances (task n q) (strange n)) (fixedTable n q) ∧
    IsGreatest (adaptiveChances (task n q) (strange n)) (adaptiveTable n q) := by
  obtain ⟨a,b⟩ := entries lo hi q
  obtain ⟨c,d⟩ := flags lo hi q
  rw [← a,← b,← c,← d]
  exact (calibrated n q).optimal _ lo

theorem forbidden (lo : 1≤n) (hi : n≤6) {q : Aim} (e : adaptiveTable n q=0)
    {u} (g : Adaptive 3 (task n q) u) : u (strange n)=0 := by
  have a := (strange_optimal lo hi q).2.2 (show u (strange n)∈adaptiveChances _ _ from ⟨u,g,rfl⟩)
  exact le_antisymm (a.trans_eq e) (Run.nonneg g _)

end

end Ternary
#print axioms Ternary.strange_optimal
#print axioms Ternary.forbidden
