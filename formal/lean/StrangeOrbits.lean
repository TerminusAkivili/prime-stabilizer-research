/- The three target spectra and their inequivalence under the determinant-one
action on the four lines, checked in the complex amplitude convention. -/
import StrangeNoEquator
namespace StrangeOrbits
open StrangePlan StrangePhase StrangeComplex StrangeSmall StrangeNoEquator Complex
open scoped ComplexConjugate

inductive Target where
  | R | T | U
deriving DecidableEq, BEq

def ket (t : Target) : Ket :=
  match t with
  | .R => fun x => if x == 2 then (-1,0) else (1,0)
  | .T => fun x => if x == 1 then (-3,-8) else (7,0)
  | .U => fun x => if x == 1 then (5,8) else (7,0)

def goal (t : Target) : Goal :=
  match t with
  | .R => .reflection
  | .T => .xi
  | .U => .conjugate

def adj (a : E) : E := (a.1-a.2,-a.2)
def ex (v : Ket) (x z : ℕ) :=
  triple fun j => times (adj (v ((j+x)%3))) (phase (z*j) (v j))

def X (j : ℕ) := if j == 0 then 0 else 1
def Z (j : ℕ) := if j == 0 then 1 else j-1
def dir (x z : ℕ) := if x%3 == 0 then 0 else 1 + x*z%3

/-- Squared magnitudes are given in units of 1/441. -/
def table (t : Target) : List ℕ :=
  match t with
  | .R => [0,49,196,196]
  | .T => [0,81,36,324]
  | .U => [0,81,324,36]

def entry (t : Target) (j : ℕ) := (table t)[j]?.getD 0
def tests (t : Target) : Bool :=
  isTarget (goal t) (ket t) && equator (ket t) && (List.range 4).all fun j =>
    441*StrangePlan.sq (ex (ket t) (X j) (Z j)) ==
      (entry t j : ℤ) * (intEnergy (ket t) : ℤ)^2

theorem table_check (t : Target) : tests t = true := by
  cases t <;> decide +kernel

theorem real_rays (t : Target) : Ray (goal t) (vec (ket t)) ∧ flatMagic (vec (ket t)) := by
  have h := table_check t
  simp only [tests,Bool.and_eq_true] at h
  exact ⟨ray_of_test _ _ h.1.1,(flat_test _).1 h.1.2⟩

theorem conjE (x : E) : embed (adj x) = conj (embed x) := by
  simp only [embed,adj,map_add,map_mul,map_intCast,bar,Int.cast_sub,Int.cast_neg]
  ring

noncomputable def expectation (v : Vec) (x z : ℕ) :=
  sum3 fun j => conj (v ((j+x)%3)) * (ω^(z*j) * v j)

theorem exact_ex (v : Ket) (x z : ℕ) :
    embed (ex v x z) = expectation (vec v) x z := by
  simp only [ex,triple,sum3,expectation,vec,embed_add,embed_mul,embed_phase,conjE]

theorem spectrum (t : Target) (j : ℕ) (hj : j < 4) :
    441 * normSq (expectation (vec (ket t)) (X j) (Z j)) =
      (entry t j : ℝ) * energy (vec (ket t))^2 := by
  have h := table_check t
  simp only [tests,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  rw [← exact_ex,← embed_sq,← energy_exact]
  exact_mod_cast h.2 j hj

/-- Four trits encode a two by two matrix, read by rows. -/
def digit (m i : ℕ) := m/3^i%3
def special (m : ℕ) :=
  (digit m 0 * digit m 3 + 2*digit m 1 * digit m 2)%3 == 1
def moved (m j : ℕ) :=
  dir (digit m 0 * X j + digit m 1 * Z j) (digit m 2 * X j + digit m 3 * Z j)
def sl := (List.range 81).filter special
def separates (u v : Target) :=
  sl.all fun m => (List.range 4).any fun j => entry u j != entry v (moved m j)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem orders : sl.length = 24 ∧
    (sl.map (fun m => (List.range 4).map (moved m))).eraseDups.length = 12 := by
  decide +kernel

theorem separate (u v : Target) (hne : u ≠ v) (m : ℕ) (hm : m < 81) (hd : special m) :
    ∃ j, j < 4 ∧ entry u j ≠ entry v (moved m j) := by
  have h : separates u v = true := by
    cases u <;> cases v <;> first | contradiction | decide +kernel
  simp only [separates,List.all_eq_true,sl,List.mem_filter,List.mem_range,
    List.any_eq_true,bne_iff_ne] at h
  exact h m ⟨hm,hd⟩

#print axioms real_rays
#print axioms spectrum
#print axioms separate
end StrangeOrbits
