import TernaryN1Nodes

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem v1_0_0_ok : Verified 1 0 v1_0_0 := .final rfl (by decide +kernel)

end Ternary.Data
