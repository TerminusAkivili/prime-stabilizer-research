import HepAffine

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
open SevenSlices (Decoder GI rot atPhase phaseGate oct out)
open Complex (I)
variable {δ : Decoder}

open SevenSliceAudit
open SevenSlices (decodesAll)
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def Hardware (l : Labels) := ∃ δ,decodesAll l δ=true ∧ lawful8 δ=true

theorem hardware_step {xs : List Labels} (h : decodesAll l δ=true)
    (g : lawful8 δ=true) (k : ∀ u∈xs,Hardware u) : ∀ u∈l::xs,Hardware u := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact ⟨δ,h,g⟩
  exact k _ e

theorem gates0 : lawful8 d0=true := by decide +kernel
theorem gates1 : lawful8 d1=true := by decide +kernel
theorem gates2 : lawful8 d2=true := by decide +kernel
theorem gates3 : lawful8 d3=true := by decide +kernel
theorem gates4 : lawful8 d4=true := by decide +kernel
theorem gates5 : lawful8 d5=true := by decide +kernel
theorem gates6 : lawful8 d6=true := by decide +kernel
theorem gates7 : lawful8 d7=true := by decide +kernel
theorem gates8 : lawful8 d8=true := by decide +kernel
theorem gates9 : lawful8 d9=true := by decide +kernel
theorem gates10 : lawful8 d10=true := by decide +kernel
theorem gates11 : lawful8 d11=true := by decide +kernel
theorem gates12 : lawful8 d12=true := by decide +kernel
theorem gates13 : lawful8 d13=true := by decide +kernel
theorem gates14 : lawful8 d14=true := by decide +kernel
theorem gates15 : lawful8 d15=true := by decide +kernel
theorem gates16 : lawful8 d16=true := by decide +kernel
theorem gates17 : lawful8 d17=true := by decide +kernel
theorem gates18 : lawful8 d18=true := by decide +kernel
theorem gates19 : lawful8 d19=true := by decide +kernel
theorem gates20 : lawful8 d20=true := by decide +kernel
theorem gates21 : lawful8 d21=true := by decide +kernel
theorem gates22 : lawful8 d22=true := by decide +kernel
theorem gates23 : lawful8 d23=true := by decide +kernel
theorem gates24 : lawful8 d24=true := by decide +kernel
theorem gates25 : lawful8 d25=true := by decide +kernel
theorem gates26 : lawful8 d26=true := by decide +kernel
theorem gates27 : lawful8 d27=true := by decide +kernel
theorem gates28 : lawful8 d28=true := by decide +kernel
theorem gates29 : lawful8 d29=true := by decide +kernel

theorem Listed.hardware (h : Listed l) : Hardware l := by
  have ok : ∀ u∈SevenFlagData.groups,Hardware u := by
    unfold SevenFlagData.groups
    refine hardware_step dec0 gates0 ?_
    refine hardware_step dec1 gates1 ?_
    refine hardware_step dec2 gates2 ?_
    refine hardware_step dec3 gates3 ?_
    refine hardware_step dec4 gates4 ?_
    refine hardware_step dec5 gates5 ?_
    refine hardware_step dec6 gates6 ?_
    refine hardware_step dec7 gates7 ?_
    refine hardware_step dec8 gates8 ?_
    refine hardware_step dec9 gates9 ?_
    refine hardware_step dec10 gates10 ?_
    refine hardware_step dec11 gates11 ?_
    refine hardware_step dec12 gates12 ?_
    refine hardware_step dec13 gates13 ?_
    refine hardware_step dec14 gates14 ?_
    refine hardware_step dec15 gates15 ?_
    refine hardware_step dec16 gates16 ?_
    refine hardware_step dec17 gates17 ?_
    refine hardware_step dec18 gates18 ?_
    refine hardware_step dec19 gates19 ?_
    refine hardware_step dec20 gates20 ?_
    refine hardware_step dec21 gates21 ?_
    refine hardware_step dec22 gates22 ?_
    refine hardware_step dec23 gates23 ?_
    refine hardware_step dec24 gates24 ?_
    refine hardware_step dec25 gates25 ?_
    refine hardware_step dec26 gates26 ?_
    refine hardware_step dec27 gates27 ?_
    refine hardware_step dec28 gates28 ?_
    refine hardware_step dec29 gates29 ?_
    simp
  exact ok _ h

end

end Heptad
#print axioms Heptad.Listed.hardware
