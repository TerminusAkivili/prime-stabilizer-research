import HepRound

namespace Heptad
open Finset RankTransfer ComplexConjugate AbelPauli
open Weyl (bracket_self bracket_scale bracket_scale_left bracket_symm)
open Fidelity (mass_scale mass_zero)
open SevenBits (bit wt pm)
open SevenFlags (Labels phase)
open scoped Classical BigOperators
noncomputable section
variable {n i j a b c d r u v w : ℕ}
variable {x y : ℂ} {ψ : Inp} {f g : Reg → ℂ} {s t : Code Reg}
   {A : Op Reg Out} {l m : Labels}
variable {π τ : Perm}
variable {o z r' : Code Reg} {K H : AddSubgroup (Label Reg)} {Y : Type} [Fintype Y]
   {V : Y → Code Reg} {p : Label Reg}

open SevenFlags (neg atom tokens key full levels parents kernels sumM potential fixedForm)
open SevenFlagData (groups table)
open SevenPaths (part)
open SevenGame (M factor m3)
open SevenAchieve (bound)
variable {G : Labels}

variable {cost : Score} {q : ℕ → Score}
open SevenAchieve (verify verifyAll listAt at_mem Plan)
open SevenPaths (aligns Placed word)
open SevenFirst (letters Counts target types available signed top)
variable {P : Plan} {b₀ : Counts}
open SevenSieve (span)

/-- The first bit marks a positive original parity. The second selects row B.
The X correction of the positive arm is absorbed into the signs. -/
def tests : Arm → Labels
  | (false,false) => [32640,923,512,480]
  | (false,true)  => [32640,17307,5248,16437]
  | (true,false)  => [16256,17307,16896,480]
  | (true,true)   => [16256,923,21632,16437]

def armG (i : Arm) := span (tests i)
def opening (i : Arm) := span ((tests i).take 2)

def bank : Arm → ℕ × ℕ
  | (false,false) => (16,1174082)
  | (false,true)  => (26,1623272)
  | (true,false)  => (22,1174082)
  | (true,true)   => (29,1751176)

def armM (i : Arm) : M :=
  let n := if i.2 then (16:ℤ) else 32
  if i.1 then ⟨0,n,0,0⟩ else ⟨n,0,0,0⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem arm_data (i : Arm) :
    (bank i).1<groups.length ∧ aligns (bank i).2 (listAt (bank i).1) (armG i)=true ∧
    (armG i).Nodup ∧ SevenFlags.gram (armG i)=armM i := by
  obtain ⟨b,c⟩ := i
  cases b <;> cases c <;> decide +kernel

theorem opening_data (i : Arm) : 0∈opening i ∧ (opening i).length=4 ∧
    ((opening i).map (·%16384)).Nodup ∧ (∀ a∈opening i,a∈armG i) ∧
    (∀ a∈opening i,∀ b∈opening i,SevenSieve.mul a b∈opening i) ∧
    (opening i).map (·%16384)=[0,16256,923,15387] := by
  obtain ⟨b,c⟩ := i
  cases b <;> cases c <;> decide +kernel

theorem opening_eq (i j : Arm) : (∀ a∈opening i,a∈opening j) → i=j := by
  obtain ⟨b,c⟩ := i;obtain ⟨d,e⟩ := j
  cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

theorem fixed_data :
    (armG (false,false)).map (·%16384)=(armG (true,false)).map (·%16384) ∧
    32640 ∈ armG (false,false) ∧ 32640 ∉ armG (true,false) := by decide +kernel

end

end Heptad
#print axioms Heptad.arm_data
#print axioms Heptad.opening_data
#print axioms Heptad.opening_eq
#print axioms Heptad.fixed_data
