/- Local three-row matrices over F_3. Labels are two packed
columns in base three. All 729 column pairs are tested. -/
import Std
namespace StrangeTripleLocal

def digit (x i : Nat) := x / 3^i % 3
def pack (i j k : Nat) := 9*(i%3) + 3*(j%3) + (k%3)
def add (a x b y : Nat) :=
  let f := fun i => a*digit x i + b*digit y i
  pack (f 2) (f 1) (f 0)

def act (m p : Nat) :=
  let x := p/27
  let y := p%27
  27*add (digit m 0) x (digit m 1) y + add (digit m 2) x (digit m 3) y

def sl (m : Nat) := (digit m 0*digit m 3+2*digit m 1*digit m 2)%3 == 1
def group := (List.range 81).filter sl

def cross (x y : Nat) :=
  let f := fun i j => digit x i*digit y j+2*digit x j*digit y i
  pack (f 1 0) (f 0 2) (f 2 1)

def tag (p : Nat) :=
  let x := p/27
  let y := p%27
  let c := cross x y
  let r := if x == 0 then y else x
  if c == 0 then min r (add 2 r 0 0) else 27+c

def all := List.range 729
def tags := (all.map tag).eraseDups
def rep (t : Nat) := (all.find? (fun p => tag p == t)).getD 0

def good (p : Nat) :=
  (group.all fun m => tag (act m p) == tag p) &&
    (group.any fun m => act m p == rep (tag p)) &&
    (group.any fun m => act m (rep (tag p)) == p)

set_option maxHeartbeats 0
set_option maxRecDepth 500000
theorem numbers : group.length = 24 ∧ tags.length = 40 ∧
    (tags.filter (· == 0)).length = 1 ∧ (tags.filter (fun t => 0 < t && t < 27)).length = 13 ∧
    (tags.filter (· > 27)).length = 26 := by decide +kernel

theorem all_good : all.all good = true := by decide +kernel

def connected (p q : Nat) :=
  ∃ a ∈ group, ∃ b ∈ group, act a p < 729 ∧ act b (act a p) = q

theorem classify {p q : Nat} (hp : p < 729) (hq : q < 729) :
    tag p = tag q ↔ connected p q := by
  have h := all_good
  simp only [all,List.all_eq_true,List.mem_range,good,Bool.and_eq_true,beq_iff_eq,
    List.any_eq_true] at h
  constructor
  · intro e
    obtain ⟨a,ha,u⟩ := (h p hp).1.2
    obtain ⟨b,hb,v⟩ := (h q hq).2
    have r : rep (tag p) < 729 := by
      unfold rep
      cases k : all.find? (fun t => tag t == tag p) with
      | none => exact Nat.zero_lt_succ _
      | some w => exact List.mem_range.mp (List.mem_of_find?_eq_some k)
    exact ⟨a,ha,b,hb,by rw [u]; exact r,by rw [u,e,v]⟩
  · rintro ⟨a,ha,b,hb,hu,rfl⟩
    rw [(h _ hu).1.1 b hb,(h _ hp).1.1 a ha]

#print axioms classify
end StrangeTripleLocal
