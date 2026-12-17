import TernaryN2Nodes

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem v2_1_0_ok : Verified 2 1 v2_1_0 := .final rfl (by decide +kernel)

theorem v2_1_1_ok : Verified 2 1 v2_1_1 := .final rfl (by decide +kernel)

end Ternary.Data
