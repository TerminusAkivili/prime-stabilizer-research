/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d6 : Axis := ⟨0,4,0⟩
theorem check6 : ok 2 d6 = true := by decide +kernel
def d7 : Axis := ⟨0,13,0⟩
theorem check7 : ok 2 d7 = true := by decide +kernel
def d8 : Axis := ⟨0,7,0⟩
theorem check8 : ok 2 d8 = true := by decide +kernel
def d9 : Axis := ⟨0,25,0⟩
theorem check9 : ok 2 d9 = true := by decide +kernel
def d10 : Axis := ⟨1,0,0⟩
theorem check10 : ok 2 d10 = true := by decide +kernel
def d11 : Axis := ⟨1,6,0⟩
theorem check11 : ok 2 d11 = true := by decide +kernel
end FourSearch
