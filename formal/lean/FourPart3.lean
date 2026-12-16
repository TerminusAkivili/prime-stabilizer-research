/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d18 : Axis := ⟨0,13,0⟩
theorem check18 : ok 3 d18 = true := by decide +kernel
def d19 : Axis := ⟨0,22,0⟩
theorem check19 : ok 3 d19 = true := by decide +kernel
def d20 : Axis := ⟨0,7,0⟩
theorem check20 : ok 3 d20 = true := by decide +kernel
def d21 : Axis := ⟨0,16,0⟩
theorem check21 : ok 3 d21 = true := by decide +kernel
def d22 : Axis := ⟨4,0,0⟩
theorem check22 : ok 3 d22 = true := by decide +kernel
def d23 : Axis := ⟨4,9,0⟩
theorem check23 : ok 3 d23 = true := by decide +kernel
end FourSearch
