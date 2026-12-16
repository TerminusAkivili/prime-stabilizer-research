/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d0 : Axis := ⟨0,1,0⟩
theorem check0 : ok 1 d0 = true := by decide +kernel
def d1 : Axis := ⟨0,4,0⟩
theorem check1 : ok 1 d1 = true := by decide +kernel
def d2 : Axis := ⟨0,13,0⟩
theorem check2 : ok 1 d2 = true := by decide +kernel
def d3 : Axis := ⟨0,3,1⟩
theorem check3 : ok 2 d3 = true := by decide +kernel
def d4 : Axis := ⟨0,12,1⟩
theorem check4 : ok 2 d4 = true := by decide +kernel
def d5 : Axis := ⟨0,1,0⟩
theorem check5 : ok 2 d5 = true := by decide +kernel
end FourSearch
