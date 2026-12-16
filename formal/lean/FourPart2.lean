/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d12 : Axis := ⟨1,24,0⟩
theorem check12 : ok 2 d12 = true := by decide +kernel
def d13 : Axis := ⟨0,9,2⟩
theorem check13 : ok 3 d13 = true := by decide +kernel
def d14 : Axis := ⟨0,3,1⟩
theorem check14 : ok 3 d14 = true := by decide +kernel
def d15 : Axis := ⟨0,12,1⟩
theorem check15 : ok 3 d15 = true := by decide +kernel
def d16 : Axis := ⟨0,21,1⟩
theorem check16 : ok 3 d16 = true := by decide +kernel
def d17 : Axis := ⟨0,4,0⟩
theorem check17 : ok 3 d17 = true := by decide +kernel
end FourSearch
