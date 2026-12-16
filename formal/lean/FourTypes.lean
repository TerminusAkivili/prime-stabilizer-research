/- First-clock pair signatures. Adding a first-row multiple and
scaling the second row are allowed only before summing its outcomes.
Local changes on its support fix the first clock. -/
import FourSearch
namespace FourTypes
open StrangePlan StrangeSmall FourSearch

def sh (w : Nat) (d : Axis) (j : Nat) :=
  if j == 0 then
    (2 * (((List.range (w-1)).map (fun i => d.q / 3^i % 3)).sum))%3
  else d.q / 3^(j-1) % 3

def cl (d : Axis) (j : Nat) :=
  if j == 0 then 0 else d.r / 3^(j-1) % 3

def tag (inside : Bool) (x z : Nat) : Nat :=
  if inside then (if x == 0 then z else 2+x)
  else if x == 0 && z == 0 then 5 else 6

def insertKey (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertKey x ys

def ordered (xs : List Nat) := xs.foldr insertKey []

theorem insert_perm (x : Nat) (xs : List Nat) : (insertKey x xs).Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [insertKey]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (.swap _ _ _)

theorem ordered_perm (xs : List Nat) : (ordered xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x _).trans (.cons _ ih)

def profile (n w : Nat) (d : Axis) (a b : Nat) :=
  let keys := (List.range n).map fun j =>
    tag (decide (j < w)) ((a*sh w d j)%3) ((a*cl d j+(if j < w then b else 0))%3)
  ordered keys

def options : List (Nat × Nat) := [(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
def covers (n w : Nat) (l : List Axis) (d : Axis) : Bool :=
  let keys := l.map fun e => profile n w e 1 0
  options.any fun u => keys.contains (profile n w d u.1 u.2)

def same (n w : Nat) (d e : Axis) : Prop :=
  ∃ a b, (a = 1 ∨ a = 2) ∧ b < 3 ∧ profile n w d a b = profile n w e 1 0

theorem cover_spec {n w : Nat} {l : List Axis} {d : Axis} (h : covers n w l d) :
    ∃ e ∈ l, same n w d e := by
  simp only [covers,List.any_eq_true,List.contains_iff_mem,List.mem_map] at h
  obtain ⟨⟨a,b⟩,k,e,r,t⟩ := h
  refine ⟨e,r,a,b,?_,?_,t.symm⟩ <;> simp [options] at k <;> omega

/-- A determinant-one transformation, written by rows. -/
def digit (m i : Nat) := m/3^i%3
def det1 (m : Nat) :=
  (digit m 0*digit m 3 + 2*digit m 1*digit m 2)%3 == 1
def act (m x z : Nat) :=
  ((digit m 0*x+digit m 1*z)%3,(digit m 2*x+digit m 3*z)%3)
def trans (inside : Bool) (x z y t m : Nat) :=
  det1 m && (!inside || act m 0 1 == (0,1)) && act m x z == (y,t)
def trial (inside : Bool) (i j : Nat) :=
  let x := i/3
  let z := i%3
  let y := j/3
  let t := j%3
  tag inside x z != tag inside y t ||
    (List.range 81).any (trans inside x z y t)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem local_action {inside : Bool} {x z y t : Nat}
    (hx : x < 3) (hz : z < 3) (hy : y < 3) (ht : t < 3)
    (h : tag inside x z = tag inside y t) :
    ∃ m, m < 81 ∧ det1 m = true ∧ (inside = true → act m 0 1 = (0,1)) ∧ act m x z = (y,t) := by
  have f : (List.range 9).all (fun i => (List.range 9).all (trial inside i)) = true := by
    cases inside <;> decide +kernel
  simp only [List.all_eq_true,List.mem_range] at f
  have k := f (3*x+z) (by omega) (3*y+t) (by omega)
  simp only [trial,show (3*x+z)/3=x by omega,show (3*x+z)%3=z by omega,
    show (3*y+t)/3=y by omega,show (3*y+t)%3=t by omega,h,bne_self_eq_false,Bool.false_or,
    List.any_eq_true,List.mem_range,trans,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq] at k
  obtain ⟨m,hm,⟨hd,hi⟩,r⟩ := k
  exact ⟨m,hm,hd,fun f => hi.resolve_left (by simp [f]),r⟩

#print axioms local_action
end FourTypes
