/- Regenerate with emitFour.py. Every last axis and all outcomes are checked. -/
import FourSearch
namespace FourSearch
open StrangePlan StrangeSmall
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def d42 : Axis := ⟨15,1,0⟩
theorem check42 : ok 4 d42 = true := by decide +kernel
def d43 : Axis := ⟨13,0,0⟩
theorem check43 : ok 4 d43 = true := by decide +kernel
def d44 : Axis := ⟨25,0,0⟩
theorem check44 : ok 4 d44 = true := by decide +kernel
def d45 : Axis := ⟨13,13,0⟩
theorem check45 : ok 4 d45 = true := by decide +kernel
def d46 : Axis := ⟨13,26,0⟩
theorem check46 : ok 4 d46 = true := by decide +kernel
end FourSearch
