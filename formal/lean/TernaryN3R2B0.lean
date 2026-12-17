import TernaryN3Nodes

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem v3_2_0_ok : Verified 3 2 v3_2_0 := .final rfl (by decide +kernel)

theorem v3_2_1_ok : Verified 3 2 v3_2_1 := .final rfl (by decide +kernel)

theorem v3_2_2_ok : Verified 3 2 v3_2_2 := .final rfl (by decide +kernel)

theorem v3_2_3_ok : Verified 3 2 v3_2_3 := .final rfl (by decide +kernel)

theorem v3_2_4_ok : Verified 3 2 v3_2_4 := .final rfl (by decide +kernel)

theorem v3_2_5_ok : Verified 3 2 v3_2_5 := .final rfl (by decide +kernel)

end Ternary.Data
