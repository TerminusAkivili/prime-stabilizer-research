/- Direct amplitude test, without the Weyl table, for one to three inputs. -/
import StrangePlan
namespace StrangeSmall
open StrangePlan

def isCubeMultiple (a b : E) : Bool :=
  a == b || phase 1 a == b || phase 2 a == b

def equator (v : Ket) : Bool :=
  let a := v 0
  let b := v 1
  let c := v 2
  a != (0,0) && sq a == sq b && sq a == sq c &&
    !(isCubeMultiple a b && isCubeMultiple a c)

/-- The clock basis and the three Fourier bases with quadratic chirps. -/
def tests (v : Ket) : Bool :=
  (List.range 4).any fun i => equator (applyCorr ⟨i,0,0,0⟩ v)

def directions (n : Nat) : List Axis :=
  ((List.range n).flatMap fun i =>
    (List.range (3^n)).flatMap fun q =>
      (List.range (3^n)).map fun r => Axis.mk q r i).filter (fun d => d.valid n)

theorem directions_spec (d : Axis) (n : Nat) :
    d ∈ directions n ↔ d.valid n = true := by
  cases d with
  | mk q r i =>
    simp [directions]
    intro h
    simp [Axis.valid] at h
    obtain ⟨⟨⟨⟨⟨hi,hq⟩,hr⟩,_⟩,_⟩,_⟩ := h
    exact ⟨i,hi,q,hq,r,hr,rfl,rfl,rfl⟩

def input (n : Nat) : Ket := fun x => (coeff n x,0)

def noLast (v : Ket) : Bool :=
  (directions 2).all fun d => (List.range 3).all fun s =>
    !tests (branch 2 d s v)

def noFirst (d : Axis) : Bool :=
  (List.range 3).all fun s => noLast (branch 3 d s (input 3))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem counts : (directions 2).length = 40 ∧ (directions 3).length = 364 := by
  decide +kernel

theorem one : tests (input 1) = false := by decide +kernel
theorem twoAll : noLast (input 2) = true := by decide +kernel
theorem threeCanonical :
    [Axis.mk 0 1 0,⟨0,4,0⟩,⟨0,13,0⟩].all noFirst = true := by decide +kernel

theorem two (d : Axis) (s : Nat) (hd : d.valid 2) (hs : s < 3) :
    tests (branch 2 d s (input 2)) = false := by
  have k := twoAll
  simp only [noLast,List.all_eq_true,directions_spec,List.mem_range,
      Bool.not_eq_true'] at k
  exact k d hd s hs

#print axioms threeCanonical
end StrangeSmall
