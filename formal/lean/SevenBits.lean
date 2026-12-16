/- Full computational-basis arrays for both seven-site arms.  Site 1 is
the least significant bit. The coefficient of a signed word includes
the factor i² from its two Y entries, when present. -/
import Std

namespace SevenBits
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bit (w i : Nat) := w/2^i%2
def wt (w : Nat) := bit w 0 + bit w 1 + bit w 2 + bit w 3 + bit w 4 + bit w 5 + bit w 6
def pm (i : Nat) : Int := if i%2 == 0 then 1 else -1

structure Word where
  x : Nat
  z : Nat
  s : Int

def Word.phase (g : Word) (w : Nat) : Int := g.s * pm (wt (g.z &&& (w ^^^ g.x)))
def Word.on (g : Word) (f : Nat → Int) (w : Nat) : Int := g.phase w * f (w ^^^ g.x)
def Word.add (g : Word) (f : Nat → Int) (w : Nat) : Int := f w + g.on f w

def first : Word := ⟨0,127,-1⟩
def second (b : Bool) : Word := ⟨27,7,if b then 1 else -1⟩
def third (b : Bool) : Word := ⟨0,if b then 41 else 4,1⟩
def fourth (b : Bool) : Word := if b then ⟨53,0,-1⟩ else ⟨96,3,1⟩

def checks (b : Bool) := [first,second b,third b,fourth b]
def legal (b : Bool) : Bool :=
  (checks b).all fun g => (checks b).all fun h =>
    (wt (g.x &&& h.z)+wt (g.z &&& h.x))%2 == 0

/-- Computational coordinate w of 16 P D_j. -/
def raw (b : Bool) (w j : Nat) : Int :=
  let f := fun u => if wt u == j then (1:Int) else 0
  (fourth b).add ((third b).add ((second b).add (first.add f))) w

def pattern (b : Bool) : Bool :=
  (List.range 128).all fun w =>
    raw b w 0 == 0 && raw b w 2 == 0 && raw b w 3 == 0 && raw b w 4 == 0 &&
    raw b w 5 == -raw b w 1 && raw b w 6 == 0 && raw b w 7 == 0

def mass (b : Bool) : Int :=
  ((List.range 128).map fun w => (raw b w 1)^2).sum

/-- Zero-pivot word. The bits i,j,k name the three free sites. -/
def zeroWord (b : Bool) (i j k : Nat) : Nat :=
  if b then 4*i+8*j+16*k+32*j+64*(1-(i+k)%2)
  else 2*i+8*j+16*k+64*(1-(i+j+k)%2)

/-- Pivot result as a two-bit integer. -/
def piv (b : Bool) (w : Nat) : Nat := bit w 0 + 2*bit w (if b then 1 else 5)
def useSecond (b : Bool) (p : Nat) := if b then bit p 1 else bit p 0
def useFourth (b : Bool) (p : Nat) := if b then (bit p 0 + bit p 1)%2 else bit p 1
def move (b : Bool) (p w : Nat) : Nat :=
  w ^^^ (useSecond b p * (second b).x) ^^^ (useFourth b p * (fourth b).x)
def corrected (b : Bool) (p w : Nat) : Int :=
  let f := fun u => raw b u 1
  let h := if useFourth b p == 1 then (fourth b).on f else f
  if useSecond b p == 1 then (second b).on h w else h w

def zeroWords (b : Bool) : List Nat :=
  (List.range 8).map fun t => zeroWord b (bit t 0) (bit t 1) (bit t 2)

def fullSupport (b : Bool) : Bool :=
  (List.range 128).all fun w =>
    let p := piv b w
    let z := move b p w
    move b p z == w && piv b z == 0 &&
    (raw b w 1 == 0 || (zeroWords b).contains z)

def allPivots (b : Bool) : Bool :=
  (List.range 4).all fun p => (zeroWords b).all fun w =>
    piv b (move b p w) == p && corrected b p w == raw b w 1

def sumBit (f : Nat → Int) := f 0 + f 1

/-- Hadamards without the common square-root normalization. -/
def decoded (b : Bool) (p i j k : Nat) : Int :=
  if b then
    sumBit fun y => pm (y*k) * corrected true p (zeroWord true j y ((i+y)%2))
  else
    sumBit fun y => sumBit fun z =>
      pm (y*z+y*j+z*k) * corrected false p (zeroWord false ((i+y+z)%2) y z)

def decodes (b : Bool) : Bool :=
  (List.range 4).all fun p => (List.range 2).all fun i =>
    (List.range 2).all fun j => (List.range 2).all fun k =>
      decoded b p i j k == (if b then 4 else 8) * pm (i*j*k)

/-- Binary Pauli expectation multiplied by 8, ignoring a phase of modulus 1. -/
def cczSign (u : Nat) := pm (bit u 0 * bit u 1 * bit u 2)
def coeff (x z : Nat) : Int := ((List.range 8).map fun w =>
  cczSign w * cczSign (w ^^^ x) * pm (wt (w &&& z))).sum
def spectra : List Int := (List.range 64).map fun j => (coeff (j%8) (j/8))^2

theorem ccz_spectrum :
    spectra.count 64 = 1 ∧ spectra.count 16 = 28 ∧ spectra.count 0 = 35 ∧
    (List.range 64).all (fun j => ((coeff (j%8) (j/8))^2 == 64) == (j == 0)) = true := by
  decide +kernel

theorem full_A :
    legal false = true ∧ pattern false = true ∧ mass false = 512 ∧
    fullSupport false = true ∧ allPivots false = true ∧ decodes false = true := by
  decide +kernel

theorem full_B :
    legal true = true ∧ pattern true = true ∧ mass true = 256 ∧
    fullSupport true = true ∧ allPivots true = true ∧ decodes true = true := by
  decide +kernel

#print axioms ccz_spectrum
#print axioms full_A
#print axioms full_B
end SevenBits
