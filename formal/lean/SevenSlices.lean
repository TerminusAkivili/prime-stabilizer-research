/- Terminal decoders for signed commuting groups.
A witness specifies coordinates and gates only. All eight weight
columns and the eight complex output signs are recomputed below. -/
import SevenFlagData
namespace SevenSlices
open SevenGame SevenBits SevenFlags SevenFlagData

abbrev GI := ℤ × ℤ
def add (a b : GI) : GI := (a.1+b.1,a.2+b.2)
def rot (q : ℕ) (a : GI) : GI :=
  match q%4 with
  | 0 => a
  | 1 => (-a.2,a.1)
  | 2 => (-a.1,-a.2)
  | _ => (a.2,-a.1)

def oct := List.range 8
def words := List.range 128

structure Decoder where
  piv : ℕ
  free : List ℕ
  slice : List ℕ
  move : List ℕ
  phaseData : List ℕ
  last : ℕ

def coord (v : List ℕ) (w : ℕ) : ℕ :=
  4*bit w v[0]! + 2*bit w v[1]! + bit w v[2]!

def atPhase (g w : ℕ) := phase g + 2*wt (clock g &&& w)

/-- The (w,j) entry of the integer matrix with columns 16 P D_j. -/
def column (h : Labels) (w j : ℕ) : GI :=
  h.foldr (fun a s =>
    let u := w ^^^ shift a
    if wt u == j then add (rot (atPhase a u) (1,0)) s else s) (0,0)

def zeroOK (h : Labels) (d : Decoder) (w : ℕ) :=
  (w &&& d.piv) == 0 && h.all fun a =>
    shift a != 0 || atPhase a w % 4 == 0

def permOK (p : List ℕ) : Bool :=
  p.length == 8 && p.all (· < 8) && p.eraseDups.length == 8 &&
    oct.all fun i => oct.all fun j =>
      p[i ^^^ j]! == (p[i]! ^^^ p[j]! ^^^ p[0]!)

def coordinates (h : Labels) (d : Decoder) : Bool :=
  d.piv < 128 && d.free.length == 3 && d.free.all (· < 7) &&
  d.slice.length == 8 && d.slice.all (· < 128) &&
  (oct.all fun j => coord d.free d.slice[j]! == j) &&
  (words.all fun w => zeroOK h d w == d.slice.contains w) &&
  ((h.map shift).eraseDups.length == 2^(wt d.piv)) &&
  ((h.map (fun g => shift g &&& d.piv)).eraseDups.length == 2^(wt d.piv)) &&
  permOK d.move && (d.last == 1 || d.last == 3) &&
  d.phaseData.length == 6 &&
  (d.phaseData.take 3).all (· < 4) && (d.phaseData.drop 3).all (· < 2)

def phaseGate (d : Decoder) (k : ℕ) :=
  let x := bit k 2
  let y := bit k 1
  let z := bit k 0
  let q := d.phaseData
  q[0]!*x + q[1]!*y + q[2]!*z + 2*(q[3]!*x*y+q[4]!*x*z+q[5]!*y*z) +
    if d.last == 3 then 2*y*z else 0

/-- The output amplitude multiplied by the common Hadamard denominator.
The mask is 1 for a single H and 3 for CZ followed by two H gates. -/
def out (h : Labels) (d : Decoder) (j y : ℕ) : GI :=
  oct.foldr (fun i t =>
    let k := d.move[i]!
    let r := y ^^^ k
    if (r &&& d.last) == r then
      add (rot (phaseGate d k + 2*wt (y &&& k &&& d.last))
        (column h d.slice[i]! j)) t
    else t) (0,0)

/-- Find a signed group element pivoting each physical coordinate to
the zero slice. The equality includes its phase on the original word. -/
def transport (h : Labels) (d : Decoder) (w : ℕ) : Bool :=
  match h.find? (fun a => ((w ^^^ shift a) &&& d.piv) == 0) with
  | none => false
  | some a =>
    let v := w ^^^ shift a
    let k := d.slice.contains v
    [1,2].all fun j =>
      rot (atPhase a w) (column h w j) == (if k then column h v j else (0,0))

def shape (h : Labels) (w : ℕ) : Bool :=
  [0,3,4,7].all (fun j => column h w j == (0,0)) &&
    [1,2].all fun j => column h w (j+4) == rot 2 (column h w j)

def toCCZ (h : Labels) (d : Decoder) (j : ℕ) :=
  oct.all fun y => out h d j y == rot (if y == 7 then 2 else 0) (out h d j 0)

def decodesAll (h : Labels) (d : Decoder) :=
  coordinates h d && (words.all (shape h)) && (words.all (transport h d)) &&
    (out h d 1 0 != (0,0) || out h d 2 0 != (0,0)) && toCCZ h d 1 && toCCZ h d 2

def Solves (h : Labels) :=
  ∃ d, coordinates h d = true ∧
    (∀ w < 128, shape h w = true ∧ transport h d w = true) ∧
    (out h d 1 0 ≠ (0,0) ∨ out h d 2 0 ≠ (0,0)) ∧
    ∀ j ∈ [1,2], ∀ y < 8, out h d j y = rot (if y = 7 then 2 else 0) (out h d j 0)

theorem recover {h : Labels} {d : Decoder} (p : decodesAll h d = true) : Solves h := by
  simp only [decodesAll,toCCZ,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,words,
    List.all_eq_true,List.mem_range,oct,beq_iff_eq] at p
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩ := p
  refine ⟨d,a,fun w hw => ⟨b w hw,c w hw⟩,e,?_⟩
  intro j hj
  simp at hj
  rcases hj with rfl|rfl
  · exact f
  · exact g

#print axioms recover
end SevenSlices
