/- Enumerate the oriented row changes used in the third-axis argument. -/
import StrangeTripleLocal
namespace StrangeRows
open StrangeTripleLocal

def det (x y z : Nat) :=
  let w := cross x y
  (digit w 2 * digit z 2 + digit w 1 * digit z 1 + digit w 0 * digit z 0) % 3

def count (t x y : Nat) := ((List.range 27).filter (fun z => det x y z == t)).length
def total (t : Nat) := ((List.range 27).map fun x => ((List.range 27).map (count t x)).sum).sum

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem counts : total 0 = 8451 ∧ total 1 = 5616 ∧ total 2 = 5616 := by decide +kernel

theorem invertible : total 1 + total 2 = 11232 := by rw [counts.2.1,counts.2.2]

#print axioms invertible
end StrangeRows
