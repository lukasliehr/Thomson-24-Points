import P24.RefData

/-! Certificate C01 of the blueprint: the kernel checks for the reference configuration. -/

namespace P24.Ref
set_option maxRecDepth 100000

theorem wide_ok : wideCheck = true := by decide +kernel
theorem mid_ok : midCheck = true := by decide +kernel
theorem digit_ok : digitCheck = true := by decide +kernel

end P24.Ref
