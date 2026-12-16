/- Enumerating the negative-axis cores, including the size-two exception. -/
import SevenHints
namespace SevenCores
open SevenGame SevenBits SevenHints SevenSieve
set_option maxHeartbeats 0
set_option maxRecDepth 300000

/-- Three membership bits at each site. The enumeration is in
nondecreasing order and finds the agreed two dependent seed patterns. -/
theorem count : (sorted 7 0 8).length = 3432 ∧ core3.length = 69 ∧
    69*255*2+2*(1023*510/6)*4 = (730830 : ℕ) := by decide +kernel
theorem triple : cores 3 = core3 := by decide +kernel
theorem dependent : cores 2 = [[16480,28672],[16510,32512]] := by decide +kernel

/-- X and Z both act with sign minus on the two chosen sites. In
computational coordinates the two opposite parities cancel separately. -/
noncomputable def pairProjection (x : Bool → ℂ) (outside : ℂ) (i j : Bool) : ℂ :=
  let odd := fun a b => if a = b then 0 else (2:ℂ) * x a * x b * outside
  odd i j - odd (!i) (!j)

theorem two_vanish (x : Bool → ℂ) (outside : ℂ) (i j : Bool) :
    pairProjection x outside i j = 0 := by
  cases i <;> cases j <;> simp [pairProjection] <;> ring

#print axioms count
#print axioms triple
#print axioms dependent
#print axioms two_vanish
end SevenCores
