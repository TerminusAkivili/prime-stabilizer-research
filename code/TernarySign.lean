import TernaryParity
import AbelMirror

namespace Ternary
open Finset
open scoped Classical BigOperators
noncomputable section
variable {n l r d : ℕ}

open AbelPauli RankTransfer ComplexConjugate
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
variable {k h : Fin r → V n} {s t : W r} {v x z : V n} {f g : W n → ℂ}
    {K : AddSubgroup (Label (W n))}

variable {y y' : Q → ℂ} {m : ℤ} {A : Op (W n) Q} {a : Good k} {p : L}

def sortingSign (y : Q → ℂ) := (frameData y dx dz).2

def inversions (y : Q → ℂ) : ℕ :=
  let a := profile y dz
  let b := profile y dx
  let c := profile y dy
  let d := profile y dw
  inv a b+inv a c+inv a d+inv b c+inv b d+inv c d

theorem sorting_formula (h : (P y).Nodup) : sortingSign y=(-1:ℤ)^inversions y := by
  simp [P] at h
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := h
  change quadSign (profile y dz) (profile y dx) (profile y dy) (profile y dw)=_
  simp only [quadSign,cmpSign,if_neg ab,if_neg ac,if_neg ad,if_neg bc,if_neg bd,
    if_neg cd,inversions,pow_add]

theorem sorting_invariant (h : Orbit y y') : sortingSign y=sortingSign y' :=
  congrArg Prod.snd (orbit_data h)

def reverseClock (p : L) : L := (p.1,-p.2)

theorem mirror_dir (p : L) : mirror Q (lab 1 p)=lab 1 (reverseClock p) := by
  apply Prod.ext
  · rfl
  exact (map_neg (frequency 1) _).symm

theorem profile_bar (y : Q → ℂ) (p : L) : profile (bar y) (reverseClock p)=profile y p := by
  rw [profile,← mirror_dir,bar_visibility];rfl

theorem mirror_entries (y : Q → ℂ) : profile (bar y) dz=profile y dz ∧
    profile (bar y) dx=profile y dx ∧ profile (bar y) dy=profile y dw ∧
    profile (bar y) dw=profile y dy := by
  exact ⟨by simpa only [show reverseClock dz= -dz by decide +kernel,profile_neg] using profile_bar y dz,by simpa only [show reverseClock dx=dx by decide +kernel] using profile_bar y dx,by simpa only [show reverseClock dw=dy by decide +kernel] using profile_bar y dw,by simpa only [show reverseClock dy=dw by decide +kernel] using profile_bar y dy⟩

theorem sorting_flip (y : Q → ℂ) : sortingSign (bar y)= -sortingSign y := by
  obtain ⟨z,x,t,u⟩ := mirror_entries y
  change quadSign (profile (bar y) dz) (profile (bar y) dx) (profile (bar y) dy)
    (profile (bar y) dw)= -quadSign (profile y dz) (profile y dx) (profile y dy) (profile y dw)
  rw [z,x,t,u,quadSign,quadSign,reverse_sign (profile y dy) (profile y dw)]
  ring

theorem parity_separates (h : (P y).Nodup) : ¬Orbit y (bar y) := by
  intro e
  have p := sorting_invariant e
  rw [sorting_flip,sorting_formula h] at p
  exact pow_ne_zero (inversions y) (by decide : (-1:ℤ)≠0) (by omega)

end

end Ternary
#print axioms Ternary.sorting_formula
#print axioms Ternary.sorting_invariant
#print axioms Ternary.sorting_flip
#print axioms Ternary.parity_separates
