/-
  Seven-copy CCZ construction. Lean 4.29.1, standard library only.
  This checks the two zero-pivot slices for all eight input weights,
  their norms including the four pivot results, and both decoders.
  The passage from these sums to arbitrary circuits is not formalized.
  Words have site 1 in the low bit. Operator coefficients below
  already include i^2 for the two occurrences of Y.
-/
import Std

namespace SevenWitness

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def parity (x : Nat) : Nat :=
  (x%2 + (x/2)%2 + (x/4)%2 + (x/8)%2 + (x/16)%2 + (x/32)%2 + (x/64)%2)%2

def wt (x : Nat) : Nat :=
  x%2 + (x/2)%2 + (x/4)%2 + (x/8)%2 + (x/16)%2 + (x/32)%2 + (x/64)%2

def sign (x : Nat) : Int := if x%2 == 0 then 1 else -1
def actPlus (x z : Nat) (sgn : Int) (f : Nat → Int) (w : Nat) : Int :=
  let h := w ^^^ x
  f w + sgn * sign (parity (h &&& z)) * f h

def index (b : Bool) (i j k : Nat) : Nat :=
  if b then 4*i+8*j+16*k+32*j+64*(1-(i+k)%2)
  else 2*i+8*j+16*k+64*(1-(i+j+k)%2)

def slice (b : Bool) (r i j k : Nat) : Int :=
  let f := fun w => if wt w == r then (1:Int) else 0
  let w := index b i j k
  let h := actPlus 27 7 (if b then 1 else -1) f
  let g := if b then actPlus 53 0 (-1) h else actPlus 96 3 1 h
  if parity w == 1 && parity (w &&& (if b then 41 else 4)) == 0
  then 4*g w else 0

def expected (b : Bool) (i j k : Nat) : Int :=
  if b then
    if j == 0 && (i == 0 || k == 0) then 4
    else if i == 1 && j == 1 && k == 0 then 4 else 0
  else
    if i+j+k == 0 then 8
    else if (i+j+k)%2 == 1 then 4 else 0

def test2 (f : Nat → Bool) : Bool := f 0 && f 1
def allBits (P : Nat → Nat → Nat → Bool) : Bool :=
  test2 fun i => test2 fun j => test2 fun k => P i j k

def correct (b : Bool) (r : Nat) : Bool :=
  allBits fun i j k =>
    let m := expected b i j k
    slice b r i j k == (if r==1 then m else if r==5 then -m else 0)

def sum2 (f : Nat → Int) : Int := f 0 + f 1
def norm (b : Bool) : Int :=
  4 * sum2 fun i => sum2 fun j => sum2 fun k =>
    let v := slice b 1 i j k
    v*v

def decodeA (i j k : Nat) : Int :=
  sum2 fun y => sum2 fun z =>
    sign (y*z + y*j + z*k) * slice false 1 ((i+y+z)%2) y z

def decodeB (i j k : Nat) : Int :=
  sum2 fun y => sign (y*k) * slice true 1 j y ((i+y)%2)

theorem arm_A :
    ([0,1,2,3,4,5,6,7].all (correct false)) = true := by decide +kernel

theorem arm_B :
    ([0,1,2,3,4,5,6,7].all (correct true)) = true := by decide +kernel

theorem probabilities :
    norm false = 2*16^2 ∧ norm true = 16^2 := by decide +kernel

theorem all_signs_A :
    (allBits fun i j k => decodeA i j k == 8 * sign (i*j*k)) = true := by
  decide +kernel

theorem all_signs_B :
    (allBits fun i j k => decodeB i j k == 4 * sign (i*j*k)) = true := by
  decide +kernel

end SevenWitness
