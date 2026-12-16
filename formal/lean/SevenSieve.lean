/- Signed-core sieve. The small symmetric columns allow a constant-size
calculation for each Pauli word. For every rank-one survivor, verify an
explicit nonidentity logical Pauli of forbidden magnitude or an explicit
site permutation into the selected terminal charts. -/
import SevenFlagData

namespace SevenSieve
open SevenFlags SevenGame SevenBits SevenFlagData

def comm (a b : ℕ) : Bool :=
  (wt (shift a &&& clock b)+wt (shift b &&& clock a))%2 == 0

def mul (a b : ℕ) : ℕ :=
  let c := (a ^^^ b)%16384
  c + ((phase a + phase b + 2*wt (shift a &&& clock b) + 8 - phase c)%4)*8192

def extend (g : Labels) (a : ℕ) : Labels := g ++ g.map (mul · a)
def span (l : Labels) := l.foldl extend [0]

def K2 (a n : ℤ) := (a*a-n)/2
/-- Symmetric matrix elements of a single signed word. m is the Hamming
weight of its shift, d and e are the two signed coordinate sums restricted
to that support and its complement. -/
def moment (g : ℕ) : M :=
  let m := wt (shift g)
  let u := wt (shift g &&& clock g)
  let v := wt (clock g) - u
  let d : ℤ := (m:ℤ)-2*u
  let e : ℤ := (7:ℤ)-m-2*v
  let q := (u+2*(g/16384))%4
  let r : ℤ := if q == 0 then 1 else if q == 2 then -1 else 0
  let i : ℤ := if q == 1 then 1 else if q == 3 then -1 else 0
  if m == 0 then ⟨e*r, K2 e 7*r,0,0⟩
  else if m == 1 then ⟨0,0,d*e*r,d*e*i⟩
  else if m == 2 then ⟨d*r,d*e*r,0,0⟩
  else if m == 3 then ⟨0,0,K2 d 3*r,K2 d 3*i⟩
  else if m == 4 then ⟨0,K2 d 4*r,0,0⟩
  else M.scalar 0

def fastGram (g : Labels) := sumM (g.map moment)

def rankOne (m : M) : Bool :=
  m.a+m.d != 0 && m.a*m.d == m.r*m.r + m.i*m.i

def moveBit (p j : ℕ) := p/8^j%8
def permOK (p : ℕ) : Bool :=
  let a := (List.range 7).map (moveBit p)
  a.all (· < 7) && a.eraseDups.length == 7
def perm (p u : ℕ) : ℕ :=
  ((List.range 7).map fun j => bit u j * 2^(moveBit p j)).sum
def relabel (p x : ℕ) :=
  perm p (shift x) + 128*perm p (clock x) + 16384*(x/16384)

def listed (g : Labels) (w : ℕ) : Bool :=
  let id := (w-16384)%32
  let p := (w-16384)/32
  match groups[id]? with
  | none => false
  | some h =>
    permOK p && g.length == 16 &&
    (h.map (relabel p)).all (fun x => g.contains x)

def forbidden (g : Labels) (m : M) (q : ℕ) : Bool :=
  let v := fastGram (g.map (mul · q))
  let s := if m.a == 0 then m.d else m.a
  let t := if m.a == 0 then v.d else v.a
  0 < q && q < 16384 && g.all (fun a => comm a q && a%16384 != q) &&
    t != 0 && 4*t*t != s*s

def accepts (g : Labels) (w : ℕ) : Bool :=
  let m := fastGram g
  if rankOne m then
    if w < 16384 then forbidden g m w else listed g w
  else true

def Trials (gs : List Labels) (ws : List ℕ) : Bool :=
  match gs,ws with
  | [],[] => true
  | g::h,w::v => accepts g w && Trials h v
  | _,_ => false

def Good (g : Labels) : Prop :=
  rankOne (fastGram g) = true →
  (∃ q, forbidden g (fastGram g) q = true) ∨ (∃ w, listed g w = true)

theorem sound {g : Labels} {w : ℕ} (h : accepts g w = true) : Good g := by
  intro r
  simp only [accepts,r,if_true] at h
  split at h
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨_,h⟩

theorem covered {gs : List Labels} {ws : List ℕ} (k : Trials gs ws = true) :
    ∀ g ∈ gs, Good g := by
  induction gs generalizing ws with
  | nil => simp
  | cons g a ih =>
    cases ws with
    | nil => contradiction
    | cons w b =>
      rw [Trials,Bool.and_eq_true] at k
      intro u h
      rcases List.mem_cons.mp h with rfl|h
      · exact sound k.1
      · exact ih k.2 u h

/-- Sorted site types are triples of membership bits in X, Z, Y supports. -/
def sorted : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_ => [[]]
  | n+1,a,b => (List.range (b-a)).flatMap fun d =>
      (sorted n (a+d) b).map ((a+d)::·)

def support (s : List ℕ) (b : ℕ) :=
  s.foldr (fun x z => bit x b + 2*z) 0

def seed (s : List ℕ) : Labels :=
  let a := support s 0
  let b := support s 1
  let c := support s 2
  if [a,b,c].all (fun w => w != 0 && wt w % 2 == 0) &&
      [a &&& b,a &&& c,b &&& c].all (fun w => wt w % 2 == 0) then
    if a == b && b == c then
      if wt a % 4 == 2 then [16384+a,16384+128*b] else []
    else [16384+a,16384+128*b,16384+129*c]
  else []

def cores (r : ℕ) := ((sorted 7 0 8).map seed).filter (fun s => s.length == r)

structure Hints where
  basis : Labels
  data : List ℕ

/-- Binary elimination on unsigned words. -/
def independent (u : Labels) := Id.run do
  let mut rows : List (ℕ × ℕ) := []
  for a in u do
    let mut z := a % 16384
    for p in rows do
      if z &&& p.1 != 0 then z := z ^^^ p.2
    if z == 0 then return false
    let b := z ^^^ (z &&& (z-1))
    rows := rows ++ [(b,z)]
  return true

def sectionOK (g : Labels) (h : Hints) : Bool :=
  h.basis.length == 8 && independent (g ++ h.basis) &&
    h.basis.all fun a => a < 16384 && g.all (fun b => comm a b)

def xspan (s : Labels) : Labels :=
  s.foldl (fun c b => c ++ c.map (· ^^^ b)) [0]

def signs (u : ℕ) := [u,u+16384]

def test3 (g : Labels) (h : Hints) :=
  let c := span g
  ((xspan h.basis).drop 1).flatMap fun u => (signs u).map (extend c)

def verify3 (g : Labels) (h : Hints) : Bool :=
  sectionOK g h && Trials (test3 g h) h.data

/-- Six-site core. Translate the first support site to zero. On the five
other sites use sorted extension columns. The last is fixed by xor.
The seventh site is zero, a line, or a plane, up to a row basis change. -/
def sixCore := [16384+63,16384+63*128]
def letter (i : ℕ) := i%2 + 128*(i/2%2)
def label (a b c d e t : ℕ) :=
  2*letter a+4*letter b+8*letter c+16*letter d+32*letter e+64*letter t

def pairs (a b c d : ℕ) : List (ℕ × ℕ) :=
  let e := a ^^^ b ^^^ c ^^^ d
  if e < d then [] else
  [0,4,8,12,9].filterMap fun t =>
    let u := label a b c d e t
    let v := label (a/4) (b/4) (c/4) (d/4) (e/4) (t/4)
    if u != 0 && v != 0 && u != v && comm u v then some (u,v) else none

def extensions (a : ℕ) : List (ℕ × ℕ) :=
  (sorted 3 a 16).flatMap fun s => pairs a s[0]! s[1]! s[2]!

def test2 (a : ℕ) : List Labels :=
  (extensions a).flatMap fun p => (signs p.1).flatMap fun u =>
    (signs p.2).map fun v => extend (extend (span sixCore) u) v

end SevenSieve
