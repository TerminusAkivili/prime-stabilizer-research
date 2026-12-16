/-
This is a policy certificate, not a stored list of probabilities.
Rejected subtrees need no measurement. Trit strings and corrections
are obtained from protocols.csv and phase_protocols.csv.
-/
import StrangePlan
open StrangePlan
namespace StrangeWitness5
set_option maxHeartbeats 35000000
set_option maxRecDepth 22000

def reflection_fixed : Plan := (.measure ⟨0,1,0⟩ .reject (.measure ⟨0,40,0⟩ .reject (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,2⟩) (.accept ⟨0,2,1,2⟩) (.accept ⟨0,1,2,2⟩)) .reject .reject) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,0⟩) (.accept ⟨0,2,2,0⟩) (.accept ⟨0,1,1,0⟩)) .reject .reject)) (.measure ⟨0,40,0⟩ .reject (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,2⟩) (.accept ⟨0,2,1,2⟩) (.accept ⟨0,1,2,2⟩)) .reject .reject) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,0⟩) (.accept ⟨0,2,2,0⟩) (.accept ⟨0,1,1,0⟩)) .reject .reject)))
theorem reflection_fixed_schedule : fixed reflection_fixed [⟨0,1,0⟩, ⟨0,40,0⟩, ⟨0,21,1⟩, ⟨7,0,0⟩] = true := by decide +kernel
theorem reflection_fixed_mass : score 5 .reflection reflection_fixed = some 2916 := by decide +kernel
#print axioms reflection_fixed_mass

def reflection_adaptive : Plan := (.measure ⟨0,1,0⟩ .reject (.measure ⟨0,40,0⟩ (.measure ⟨9,3,1⟩ .reject (.measure ⟨1,6,0⟩ .reject (.accept ⟨2,0,0,0⟩) (.accept ⟨2,0,2,2⟩)) (.measure ⟨1,6,0⟩ .reject (.accept ⟨2,0,2,0⟩) (.accept ⟨2,0,0,2⟩))) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,2⟩) (.accept ⟨0,2,1,2⟩) (.accept ⟨0,1,2,2⟩)) .reject .reject) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,0⟩) (.accept ⟨0,2,2,0⟩) (.accept ⟨0,1,1,0⟩)) .reject .reject)) (.measure ⟨0,40,0⟩ (.measure ⟨9,3,1⟩ .reject (.measure ⟨1,6,0⟩ .reject (.accept ⟨2,0,0,0⟩) (.accept ⟨2,0,2,2⟩)) (.measure ⟨1,6,0⟩ .reject (.accept ⟨2,0,2,0⟩) (.accept ⟨2,0,0,2⟩))) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,2⟩) (.accept ⟨0,2,1,2⟩) (.accept ⟨0,1,2,2⟩)) .reject .reject) (.measure ⟨0,21,1⟩ (.measure ⟨7,0,0⟩ (.accept ⟨0,0,0,0⟩) (.accept ⟨0,2,2,0⟩) (.accept ⟨0,1,1,0⟩)) .reject .reject)))
theorem reflection_adaptive_mass : score 5 .reflection reflection_adaptive = some 4860 := by decide +kernel
#print axioms reflection_adaptive_mass

end StrangeWitness5
