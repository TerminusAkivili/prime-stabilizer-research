import TernaryN6Nodes

namespace Ternary.Data
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem v6_5_273_ok : Verified 6 5 v6_5_273 := .final rfl (by decide +kernel)

end Ternary.Data
