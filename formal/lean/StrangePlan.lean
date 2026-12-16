/-
Pure Lean replay of a ternary measurement policy.  The input is the full
unnormalized product of (0,1,-1).  Only the directions and leaf corrections
are supplied, never a state, a success probability or a list of amplitudes.
Trit 0 in the packed index is the first (leftmost) site.
-/
import Std

namespace StrangePlan

abbrev E := Int × Int
abbrev Ket := Nat → E

def plus (x y : E) : E := (x.1+y.1,x.2+y.2)
def times (x y : E) : E :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def phase (k : Nat) (x : E) : E :=
  if k%3 == 0 then x else if k%3 == 1 then (-x.2,x.1-x.2) else (x.2-x.1,-x.1)
def sq (x : E) : Int := x.1*x.1-x.1*x.2+x.2*x.2
def triple (f : Ket) : E := plus (f 0) (plus (f 1) (f 2))

def coeff : Nat → Nat → Int
  | 0,_ => 1
  | n+1,x => if x%3 == 0 then 0
      else if x%3 == 1 then coeff n (x/3) else -coeff n (x/3)

def dot : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,y => x%3*(y%3) + dot n (x/3) (y/3)

def tritAdd : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | n+1,x,t,q => (x + t*q)%3 + 3*tritAdd n (x/3) t (q/3)

/-- The pivot is explicit so that a malformed direction can be rejected. -/
structure Axis where
  q : Nat
  r : Nat
  index : Nat
deriving DecidableEq, BEq

def Axis.valid (d : Axis) (n : Nat) : Bool :=
  let p := 3^d.index
  d.index < n && d.q < 3^n && d.r < 3^n && d.q%p == 0 && d.r%p == 0 &&
    (d.q/p%3 == 1 || (d.q/p%3 == 0 && d.r/p%3 == 1))

def Axis.dual (d : Axis) := d.q/3^d.index%3 == 0

/-- For a pure clock the inverse Fourier sum collapses to the single
congruent component. For a mixed observable with a clock pivot the
preliminary inverse Fourier transform contributes one extra factor 3
to the squared denominator. -/
def Axis.scale (d : Axis) : Nat :=
  if d.q == 0 then 1 else if d.dual then 9 else 3

def branch (n : Nat) (d : Axis) (s : Nat) (v : Ket) : Ket := fun y =>
  let p := 3^d.index
  let u := y%p + 3*(y-y%p)
  let r := if d.dual then d.r-p else d.r
  let k := s + dot n u r
  if d.q == 0 then v (u + p*((2*k)%3))
  else
    let e := dot n d.q r
    triple fun t =>
      let w := tritAdd n u t d.q
      let a := if d.dual then triple fun h => phase (2*h*t) (v (w+h*p)) else v w
      phase (2*k*t+e*t*t) a

/-- 0 means no Fourier, otherwise the chirp exponent is f-1. -/
structure Corr where
  f : Nat
  l : Nat
  k : Nat
  j : Nat
deriving DecidableEq, BEq

def applyCorr (c : Corr) (v : Ket) : Ket := fun i =>
  let y := (i+c.j)%3
  let w := if c.f == 0 then v y else
    triple fun t => phase (t*y+(c.f-1)*t*t) (v t)
  phase (c.l*y+c.k*y*y) w

inductive Goal where
  | reflection | xi | conjugate | either | flat
deriving DecidableEq, BEq, Repr

def isTarget (g : Goal) (v : Ket) : Bool :=
  let a := v 0
  let b := v 1
  let c := v 2
  let reflection := a == b && c == (-a.1,-a.2)
  let xi := a == c && times a (-3,-8) == times b (7,0)
  let conjugate := a == c && times a (5,8) == times b (7,0)
  a != (0,0) && match g with
    | .reflection => reflection
    | .xi => xi
    | .conjugate => conjugate
    | .either => xi || conjugate
    | .flat => reflection || xi || conjugate

inductive Plan where
  | reject
  | accept (c : Corr)
  | measure (d : Axis) (a b c : Plan)

/-- A fixed protocol is allowed to skip unsuccessful subtrees. -/
def fixed : Plan → List Axis → Bool
  | .reject,_ => true
  | .accept _,ds => ds.isEmpty
  | .measure d a b c, ds => match ds with
    | [] => false
    | h::hs => d == h && fixed a hs && fixed b hs && fixed c hs

def combine (x y z : Option Nat) : Option Nat := do
  let a ← x
  let b ← y
  let c ← z
  return a+b+c

/-- Reject malformed plans, zero accepted leaves, non-integral scores,
and leaves where even the ray is wrong. Mass units are 6^(-n) at root. -/
def replay (g : Goal) (units : Nat) : Plan → Nat → Nat → Ket → Option Nat
  | .reject,_,_,_ => some 0
  | .accept c,n,d,v =>
    if n == 1 && c.f ≤ 3 && c.j < 3 && c.l < 3 && c.k < 3 &&
       isTarget g (applyCorr c v) then
      let m := (sq (v 0) + sq (v 1) + sq (v 2)).toNat * units
      if d != 0 && m != 0 && m%d == 0 then some (m/d) else none
    else none
  | .measure a u v w,n,d,y =>
    if n > 1 && a.valid n then
      let b := d*a.scale
      combine (replay g units u (n-1) b (branch n a 0 y))
              (replay g units v (n-1) b (branch n a 1 y))
              (replay g units w (n-1) b (branch n a 2 y))
    else none

def score (n : Nat) (g : Goal) (p : Plan) : Option Nat :=
  replay g (6^n) p n (2^n) (fun x => (coeff n x,0))

end StrangePlan
