/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d24 : Axis := ⟨4,18,0⟩
theorem check24 : ok 3 d24 = true := by decide +kernel
def d25 : Axis := ⟨7,0,0⟩
theorem check25 : ok 3 d25 = true := by decide +kernel
def d26 : Axis := ⟨7,9,0⟩
theorem check26 : ok 3 d26 = true := by decide +kernel
def d27 : Axis := ⟨7,4,0⟩
theorem check27 : ok 3 d27 = true := by decide +kernel
def d28 : Axis := ⟨7,13,0⟩
theorem check28 : ok 3 d28 = true := by decide +kernel
def d29 : Axis := ⟨7,8,0⟩
theorem check29 : ok 3 d29 = true := by decide +kernel
end FourSearch
