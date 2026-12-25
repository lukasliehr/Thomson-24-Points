import P24.RefTabData
import P24.RefData

/-! Kernel checks of the tables of the local certificate and of the reference products. -/

namespace P24.Ref
set_option maxRecDepth 100000

theorem prod_ok : checkS pr bi nearB nearC = true := by decide +kernel
theorem tab0_ok : check0 pr bi tabs nearB nearC = true := by decide +kernel
theorem tabA_ok : checkH pr bi tabs nearB nearC 0 8 = true := by decide +kernel
theorem tabB_ok : checkH pr bi tabs nearB nearC 8 8 = true := by decide +kernel
theorem tabC_ok : checkH pr bi tabs nearB nearC 16 7 = true := by decide +kernel

end P24.Ref
