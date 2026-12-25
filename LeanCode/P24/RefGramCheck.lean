import P24.RefGramData
import P24.RefTabData
import P24.RefMatch

/-! Kernel checks of the local certificate: positivity of the Gram matrix and comparison with the star tensors. -/

namespace P24.Ref
set_option maxRecDepth 100000

theorem gram_ok : CAP.PSD.check gramP gramRows gramCols = true := by decide +kernel
theorem two_ok : okTwo gramRows tabs 5278440 = true := by decide +kernel
theorem three0_ok : okThree gramRows tabs 11216218 0 = true := by decide +kernel
theorem three1_ok : okThree gramRows tabs 11216218 1 = true := by decide +kernel
theorem three2_ok : okThree gramRows tabs 11216218 2 = true := by decide +kernel
theorem four00_ok : okFour gramRows tabs 4256819840 0 0 = true := by decide +kernel
theorem four01_ok : okFour gramRows tabs 4256819840 0 1 = true := by decide +kernel
theorem four02_ok : okFour gramRows tabs 4256819840 0 2 = true := by decide +kernel
theorem four11_ok : okFour gramRows tabs 4256819840 1 1 = true := by decide +kernel
theorem four12_ok : okFour gramRows tabs 4256819840 1 2 = true := by decide +kernel
theorem four22_ok : okFour gramRows tabs 4256819840 2 2 = true := by decide +kernel

end P24.Ref
