import P24.AngFitDef
import T24.Ang.F043
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl298 : Closed box298 := closed_of (by decide +kernel) go298 (by decide +kernel)
theorem cl299 : Closed box299 := closed_of (by decide +kernel) go299 (by decide +kernel)
end P24.Ang
