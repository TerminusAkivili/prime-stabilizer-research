/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d30 : Axis := ⟨7,17,0⟩
theorem check30 : ok 3 d30 = true := by decide +kernel
def d31 : Axis := ⟨0,9,2⟩
theorem check31 : ok 4 d31 = true := by decide +kernel
def d32 : Axis := ⟨0,12,1⟩
theorem check32 : ok 4 d32 = true := by decide +kernel
def d33 : Axis := ⟨0,21,1⟩
theorem check33 : ok 4 d33 = true := by decide +kernel
def d34 : Axis := ⟨21,0,1⟩
theorem check34 : ok 4 d34 = true := by decide +kernel
def d35 : Axis := ⟨21,12,1⟩
theorem check35 : ok 4 d35 = true := by decide +kernel
end FourSearch
