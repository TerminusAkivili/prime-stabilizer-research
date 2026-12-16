/-
  Finite algebraic replay for the four-input policies in "Exact conversion
  of Strange states". Uses only the Lean standard library and kernel
  reduction. The measurement interpretation and the optimality argument
  are not formalized here.

  In the adaptive policy, s = 0 uses directions 000110,1002.
  All other cases use 000102,1020. The initial direction is 01010101.
  The first inverse Fourier contraction has been summed, giving
  x = -s-a-b-c. Each branch mass is in units of 1/(16*27).
-/
import Std

namespace StrangeFour
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

abbrev E := Int × Int
def plus (x y : E) : E := (x.1+y.1, x.2+y.2)
def phase (k : Int) (x : E) : E :=
  if k%3=0 then x else if k%3=1 then (-x.2,x.1-x.2) else (x.2-x.1,-x.1)
def abs2 (x : E) : Int := x.1*x.1-x.1*x.2+x.2*x.2
def sum3 (f : Int → E) : E := plus (f 0) (plus (f 1) (f 2))
def sumI (f : Int → Int) : Int := f 0 + f 1 + f 2
def sgn (x : Int) : Int := if x%3=0 then 0 else if x%3=1 then 1 else -1
def input (s a b c : Int) : Int := sgn (-s-a-b-c)*sgn a*sgn b*sgn c

/-- Two inverse Fourier operations in step two and a final orbit sum.
    The squared scale before initial normalization is 1/27. -/
def zeroBranch (b t y : Int) : E :=
  sum3 fun a => sum3 fun j => sum3 fun x =>
    phase (-(t+2*y)*a-(x-y)*(b+j)) (input 0 a j x, 0)

/-- A second clock measurement followed by one orbit sum.
    The squared scale before initial normalization is 1/3. -/
def otherBranch (s b t y : Int) : E :=
  sum3 fun a =>
    let c := y+2*a
    phase (-t*a) (input s a (-b-2*c) c, 0)

def weight (adaptive : Bool) (s b t : Int) : Int :=
  if adaptive && s==0 then sumI fun y => abs2 (zeroBranch b t y)
  else 9 * sumI (fun y => abs2 (otherBranch s b t y))

def accept (adaptive : Bool) (s b : Int) (t : Int) : Bool :=
  if s==0 then adaptive && b != 0 && t != 0 else b==0

def corrected (s b t y : Int) : E :=
  if s=0 then
    let j := if t=1 then 0 else 2
    let k := if b=t then 0 else 2
    let z := (y+j)%3
    phase (k*z*z) (sum3 fun a => phase (a*z+a*a) (zeroBranch b t a))
  else
    let z := (y+(if s=1 then 2 else 0))%3
    phase (-t*z+s*t*z*z) (otherBranch s b t z)

def all3 (P : Int → Bool) : Bool := P 0 && P 1 && P 2
def good (s b t : Int) : Bool :=
  if accept true s b t then
    let x := corrected s b t 0
    let y := corrected s b t 1
    let z := corrected s b t 2
    weight true s b t == 27 && abs2 x != 0 && x==y && plus x z == (0,0)
  else true

def mass (adaptive selected : Bool) : Int :=
  sumI fun s => sumI fun b => sumI fun t =>
    if selected && !accept adaptive s b t then 0 else weight adaptive s b t

theorem corrections_on_zero :
    all3 (fun b => all3 (good 0 b)) = true := by decide +kernel
theorem corrections_on_one :
    all3 (fun b => all3 (good 1 b)) = true := by decide +kernel
theorem corrections_on_two :
    all3 (fun b => all3 (good 2 b)) = true := by decide +kernel

theorem total_adaptive : mass true false = 432 := by decide +kernel
theorem total_fixed : mass false false = 432 := by decide +kernel
theorem success_adaptive : mass true true = 270 := by decide +kernel
theorem success_fixed : mass false true = 162 := by decide +kernel
theorem adaptive_ratio : 8 * mass true true = 5 * mass true false := by
  rw [success_adaptive, total_adaptive]
  decide
theorem fixed_ratio : 8 * mass false true = 3 * mass false false := by
  rw [success_fixed, total_fixed]
  decide

end StrangeFour

