import TernaryN4Nodes

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem v4_3_13_ok : Verified 4 3 v4_3_13 := .final rfl (by decide +kernel)

theorem v4_3_14_ok : Verified 4 3 v4_3_14 := .final rfl (by decide +kernel)

theorem v4_3_15_ok : Verified 4 3 v4_3_15 := .final rfl (by decide +kernel)

end Ternary.Data
