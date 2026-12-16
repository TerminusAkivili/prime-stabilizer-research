/- Direct four-input upper bounds in the amplitude convention.
Each subproblem has a chosen first weight and one second direction.
The final direction may depend on both previous outcomes. -/
import StrangeSmall

namespace FourSearch
open StrangePlan StrangeSmall

def tri (f : Nat → Nat) : Nat := f 0 + f 1 + f 2

def first (w : Nat) : Axis := ⟨0,(3^w-1)/2,0⟩

def lastKet (w : Nat) (d : Axis) (s t : Nat) (e : Axis) (r : Nat) :=
  branch 2 e r (branch 3 d t (branch 4 (first w) s (input 4)))

/-- Born mass in 1/1296 units, using that the first pivot is a pure clock. -/
def benefit (w : Nat) (d : Axis) (s t : Nat) (e : Axis) (r : Nat) : Nat :=
  let v := lastKet w d s t e r
  if tests v then (sq (v 0) + sq (v 1) + sq (v 2)).toNat * (81 / (d.scale*e.scale)) else 0

def units (w : Nat) (d : Axis) (s t : Nat) (e : Axis) :=
  tri (benefit w d s t e)

def cap (w s : Nat) : Nat :=
  match w with
  | 1 => 0
  | 2 => if s == 0 then 486 else 0
  | 3 => if s == 0 then 0 else 324
  | _ => if s == 0 then 324 else 243

def best (w : Nat) (d : Axis) (s t : Nat) :=
  ((directions 2).map (units w d s t)).foldr max 0

def total (w : Nat) (d e : Axis) :=
  tri fun s => tri fun t => units w d s t e

def ok (w : Nat) (d : Axis) : Bool :=
  d.valid 3 &&
  ((List.range 3).all fun s => tri (best w d s) ≤ cap w s) &&
  (directions 2).all (fun e => total w d e ≤ 486)

theorem dominates (f : Axis → Nat) (l : List Axis) (e : Axis) (h : e ∈ l) :
    f e ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem fixed_bound {w : Nat} {d : Axis} (ho : ok w d = true)
    {e : Axis} (he : e.valid 2) : total w d e ≤ 486 := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,directions_spec,decide_eq_true_eq] at ho
  exact ho.2 e he

theorem branch_bound {w : Nat} {d : Axis} (ho : ok w d = true)
    {s : Nat} (hs : s < 3) (e : Nat → Axis) (he : ∀ t, t < 3 → (e t).valid 2) :
    tri (fun t => units w d s t (e t)) ≤ cap w s := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ho
  refine Nat.le_trans ?_ (ho.1.2 s hs)
  have k (t : Nat) (ht : t < 3) : units w d s t (e t) ≤ best w d s t :=
    dominates _ _ _ ((directions_spec _ _).2 (he t ht))
  exact Nat.add_le_add (Nat.add_le_add (k 0 (by decide)) (k 1 (by decide))) (k 2 (by decide))

theorem adaptive_bound {w : Nat} {d : Nat → Axis} (ho : ∀ s, s < 3 → ok w (d s) = true)
    (e : Nat → Nat → Axis) (he : ∀ s, s < 3 → ∀ t, t < 3 → (e s t).valid 2) :
    tri (fun s => tri (fun t => units w (d s) s t (e s t))) ≤ 810 := by
  have k (s : Nat) (hs : s < 3) := branch_bound (ho s hs) hs (e s) (he s hs)
  have p : tri (cap w) ≤ 810 := by
    unfold tri cap
    split <;> decide
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (k 0 (by decide)) (k 1 (by decide)))
    (k 2 (by decide))) p

end FourSearch
