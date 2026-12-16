/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d36 : Axis := ⟨21,24,1⟩
theorem check36 : ok 4 d36 = true := by decide +kernel
def d37 : Axis := ⟨0,13,0⟩
theorem check37 : ok 4 d37 = true := by decide +kernel
def d38 : Axis := ⟨0,22,0⟩
theorem check38 : ok 4 d38 = true := by decide +kernel
def d39 : Axis := ⟨0,25,0⟩
theorem check39 : ok 4 d39 = true := by decide +kernel
def d40 : Axis := ⟨21,1,0⟩
theorem check40 : ok 4 d40 = true := by decide +kernel
def d41 : Axis := ⟨21,25,0⟩
theorem check41 : ok 4 d41 = true := by decide +kernel
end FourSearch
