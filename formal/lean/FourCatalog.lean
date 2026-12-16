import FourTypes
namespace FourCatalog
open StrangePlan StrangeSmall FourTypes
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def choices : Nat → List Axis
  | 1 => [⟨0,1,0⟩,⟨0,4,0⟩,⟨0,13,0⟩]
  | 2 => [⟨0,3,1⟩,⟨0,12,1⟩,⟨0,1,0⟩,⟨0,4,0⟩,⟨0,13,0⟩,⟨0,7,0⟩,⟨0,25,0⟩,⟨1,0,0⟩,⟨1,6,0⟩,⟨1,24,0⟩]
  | 3 => [⟨0,9,2⟩,⟨0,3,1⟩,⟨0,12,1⟩,⟨0,21,1⟩,⟨0,4,0⟩,⟨0,13,0⟩,⟨0,22,0⟩,⟨0,7,0⟩,⟨0,16,0⟩,⟨4,0,0⟩,⟨4,9,0⟩,⟨4,18,0⟩,⟨7,0,0⟩,⟨7,9,0⟩,⟨7,4,0⟩,⟨7,13,0⟩,⟨7,8,0⟩,⟨7,17,0⟩]
  | 4 => [⟨0,9,2⟩,⟨0,12,1⟩,⟨0,21,1⟩,⟨21,0,1⟩,⟨21,12,1⟩,⟨21,24,1⟩,⟨0,13,0⟩,⟨0,22,0⟩,⟨0,25,0⟩,⟨21,1,0⟩,⟨21,25,0⟩,⟨15,1,0⟩,⟨13,0,0⟩,⟨25,0,0⟩,⟨13,13,0⟩,⟨13,26,0⟩]
  | _ => []

theorem cover1 : (directions 3).all (covers 4 1 (choices 1)) = true := by decide +kernel
theorem cover2 : (directions 3).all (covers 4 2 (choices 2)) = true := by decide +kernel
theorem cover3 : (directions 3).all (covers 4 3 (choices 3)) = true := by decide +kernel
theorem cover4 : (directions 3).all (covers 4 4 (choices 4)) = true := by decide +kernel

theorem reduction {w : Nat} (hw : 1 ≤ w) (hu : w ≤ 4) {d : Axis} (hd : d.valid 3) :
    ∃ e ∈ choices w, same 4 w d e := by
  have h : (directions 3).all (covers 4 w (choices w)) = true := by
    have cases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact cover1
    · exact cover2
    · exact cover3
    · exact cover4
  exact cover_spec (List.all_eq_true.mp h d ((directions_spec _ _).2 hd))

#print axioms reduction
end FourCatalog
