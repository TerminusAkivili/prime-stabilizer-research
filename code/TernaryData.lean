import Std

namespace Ternary

/- Six-bit lanes. Each lane of a linear combination contains at most
12 products of two trits, so the sum before reduction is at most 48. -/

def wide : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => x%3 + 64*wide d (x/3)

def small : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, x => x%64%3 + 3*small d (x/64)

def mix (x : Nat) : List Nat → Nat
  | [] => 0
  | a::b => x%3*a + mix (x/3) b

def column (j : Nat) : List Nat → Nat
  | [] => 0
  | a::b => (a/3^j)%3 + 64*column j b

def cols (k : Nat) (a : List Nat) := (List.range k).map (fun j => column j a)
def mul (k : Nat) (c : List Nat) (x : Nat) := small k (mix x c)

def symp : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    ((x%64)*(y/64%64) + 2*(x/64%64)*(y%64) + symp n (x/4096) (y/4096))%3

def atN (a : List Nat) (i : Nat) := (a[i]?).getD 0
def allN (n : Nat) (f : Nat → Bool) := (List.range n).all f

def block (a : Nat) := a / 81
def legal (a : Nat) : Bool :=
  ((a%3)*(a/27%3) + 2*(a/3%3)*(a/9%3))%3 == 1

def permOK (n : Nat) (p : List Nat) :=
  p.length == n && p.all legal && allN n fun i => (p.map block).contains i

def site (a v : Nat) :=
  let x := v/4096^(block a)
  let u := ((x%64)*(a%3) + (x/64%64)*(a/3%3))%3
  let w := ((x%64)*(a/9%3) + (x/64%64)*(a/27%3))%3
  u+64*w

def move (v : Nat) : List Nat → Nat
  | [] => 0
  | a::b => site a v + 4096*move v b

def J (i j : Nat) : Nat :=
  if i/2 == j/2 && i != j then (if i%2 == 0 then 1 else 2) else 0

structure Frame where
  k : List Nat
  u : List Nat
  d : List Nat

/-- A dual test for independence, followed by a symplectic basis of the quotient. -/
def frameOK (n r l : Nat) (f : Frame) : Bool :=
  f.k.length == r && f.u.length == l && f.d.length == r &&
  (f.k++f.u++f.d).all (fun t => wide (2*n) (small (2*n) t) == t) &&
  (allN r fun i => (allN r fun j =>
    (symp n (atN f.k i) (atN f.k j) == 0) &&
    (symp n (atN f.k i) (atN f.d j) == (if i == j then 1 else 0))) &&
    allN l fun j => symp n (atN f.k i) (atN f.u j) == 0) &&
  allN l fun i => allN l fun j => symp n (atN f.u i) (atN f.u j) == J i j

/-- The five undiscounted success masses, in units of 6^(-n). -/
structure Pay where
  any : Nat
  ref : Nat
  phase : Nat
  pos : Nat
  neg : Nat
deriving DecidableEq, BEq

def Pay.zero : Pay := ⟨0,0,0,0,0⟩
def Pay.add (a b : Pay) : Pay :=
  ⟨a.any+b.any,a.ref+b.ref,a.phase+b.phase,a.pos+b.pos,a.neg+b.neg⟩
def Pay.best (a b : Pay) : Pay :=
  ⟨max a.any b.any,max a.ref b.ref,max a.phase b.phase,max a.pos b.pos,max a.neg b.neg⟩

def unpack (x : Nat) : Pay :=
  ⟨x%65536, (x >>> 16)%65536, (x >>> 32)%65536, (x >>> 48)%65536, (x >>> 64)%65536⟩
def entry (a x : Nat) := a >>> (80*x) % 1208925819614629174706176
def score (a x : Nat) := unpack (entry a x)

structure Node where
  f : Frame
  fixed : Pay
  adaptive : Nat

structure Sym where
  p : List Nat
  b : List Nat
  a : List Nat
  g : List Nat

/-- The image of K is BK and that of the quotient basis U is AK+GU. -/
def symOK (n r l : Nat) (v : Node) (s : Sym) : Bool :=
  let f := v.f
  permOK n s.p && s.b.length == r && s.g.length == l &&
  (allN r fun i =>
    small (2*n) (move (atN f.k i) s.p) == mul (2*n) f.k (atN s.b i)) &&
  (allN l fun i =>
    small (2*n) (move (atN f.u i) s.p) ==
      small (2*n) (mix (atN s.a i) f.k + mix (atN s.g i) f.u)) &&
  (v.adaptive == 0 || allN (3^r) fun j =>
    entry v.adaptive (mul r (cols r s.b) j) == entry v.adaptive j)

structure Edge where
  x : Nat
  p : List Nat
  a : List Nat
  child : Node

def lastRow (l : Nat) (f : Frame) (x : Nat) : Nat :=
  mix (x%3^l) f.u

/-- Child generators are A times the moved and extended parent basis. -/
def edgeOK (n r l : Nat) (f : Frame) (e : Edge) :=
  let rows := f.k ++ [lastRow l f e.x]
  let acted := rows.map (fun v => move v e.p)
  0 < e.x && e.x < 3^l && permOK n e.p && e.a.length == r+1 &&
  allN (r+1) fun i => small (2*n) (atN e.child.f.k i) == mul (2*n) acted (atN e.a i)

inductive Cover where
  | hit
  | cut (j : Nat)
  | fork (a b c : Cover)

/-- A cut decreases the high part regardless of the unspecified low trits. -/
def coverOK (l : Nat) (gs : List Sym) (es : List Edge) (x b : Nat) : Cover → Bool
  | .hit => b == 0 && (x == 0 || (es.map Edge.x).contains x)
  | .cut j =>
    match gs[j]? with
    | none => false
    | some g =>
      (allN b fun i => atN g.g i < 3^b) &&
        (mul l (g.g.map (wide l)) x) / 3^b < x/3^b
  | .fork u v w =>
    match b with
    | 0 => false
    | i+1 => coverOK l gs es x i u && coverOK l gs es (x+3^i) i v &&
      coverOK l gs es (x+2*3^i) i w

def value (r : Nat) (s : Nat) (e : Edge) : Pay :=
  if e.child.adaptive == 0 then Pay.zero else
  let c := cols (r+1) e.a
  let t := fun j => score e.child.adaptive (mul (r+1) c (s+3^r*j))
  (t 0).add ((t 1).add (t 2))

def best (es : List Edge) (q : Edge → Pay) : Pay :=
  (es.map q).foldr Pay.best Pay.zero

def dpOK (r : Nat) (v : Node) (es : List Edge) :=
  best es (fun e => e.child.fixed) == v.fixed &&
    allN (3^r) fun s => best es (value r s) == score v.adaptive s

def checked (n r l : Nat) (v : Node) (gs : List Sym) (es : List Edge) (c : Cover) :=
  frameOK n r l v.f && gs.all (symOK n r l v) && es.all (edgeOK n r l v.f) &&
    coverOK l gs es 0 l c && dpOK r v es

end Ternary

