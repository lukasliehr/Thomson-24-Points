import P24.AngFitDef
import T24.Ang.F074
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl501 : Closed box501 := closed_of (by decide +kernel) go501 (by decide +kernel)
end P24.Ang
