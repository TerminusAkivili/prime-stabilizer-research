import TernaryData
import StrangePlan

namespace Ternary

open StrangePlan
def seed : Nat → Nat → Int
  | 0,_ => 1
  | n+1,x =>
    let a := seed n (x/4096)
    if x%64%3 == 0 && x/64%64%3 == 0 then 2*a else -a

def turn (x y z : E) (i : Nat) :=
  plus x (plus (phase i y) (phase (2*i) z))

def braid : List E → List E → List E → List E
  | x::xs, y::ys, z::zs =>
    turn x y z 0 :: turn x y z 1 :: turn x y z 2 :: braid xs ys zs
  | _,_,_ => []

/-- Unnormalized Fourier transform of the input expectation on an affine coset. -/
def fft (n : Nat) : List Nat → Nat → List E
  | [],v => [(seed n v,0)]
  | k::ks,v => braid (fft n ks v) (fft n ks (v+k)) (fft n ks (v+2*k))

def lookup (v : List E) (i : Nat) := (v[i]?).getD (0,0)

def rot (x y z a b c : Int) :=
  (x==a && y==b && z==c) || (x==b && y==c && z==a) || (x==c && y==a && z==b)

def orderOK (a b c d x y z : Int) :=
  (a==0 && rot b c d x y z) || (b==0 && rot a d c x y z) ||
  (c==0 && rot d a b x y z) || (d==0 && rot c b a x y z)

/-- Positions 0,1,2,3 denote Z,X,XZ,XZ². A match uses an even permutation. -/
def kind (m a b c d : Int) : Nat :=
  let w := m*m
  if m == 0 || !(a==0 || b==0 || c==0 || d==0) || a==w || b==w || c==w || d==w then 0
  else if orderOK (9*a) (9*b) (9*c) (9*d) w (4*w) (4*w) then 1
  else if orderOK (49*a) (49*b) (49*c) (49*d) (9*w) (4*w) (36*w) then 2
  else if orderOK (49*a) (49*b) (49*c) (49*d) (9*w) (36*w) (4*w) then 3
  else 4

def give (m k : Nat) : Pay :=
  if k==1 then ⟨m,m,0,0,0⟩
  else if k==2 then ⟨m,0,m,m,0⟩
  else if k==3 then ⟨m,0,m,0,m⟩
  else Pay.zero

def leafOK (n : Nat) (v : Node) (i : Nat) :=
  let f := v.f
  let x := atN f.u 0
  let z := atN f.u 1
  let wave := fun w => lookup (fft n f.k w) i
  let m := wave 0
  let k := kind m.1 (sq (wave z)) (sq (wave x)) (sq (wave (x+z))) (sq (wave (x+2*z)))
  m.2 == 0 && decide (0 ≤ m.1) && k < 4 &&
    give (3*m.1.toNat) k == score v.adaptive i

def terminal (n r : Nat) (v : Node) :=
  frameOK n r 2 v.f && (allN (3^r) (leafOK n v)) &&
    ((List.range (3^r)).map (score v.adaptive)).foldr Pay.add Pay.zero == v.fixed

end Ternary

