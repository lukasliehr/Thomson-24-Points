import P24.AngFitDef
import T24.Ang.F044
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl300 : Closed box300 := closed_of (by decide +kernel) go300 (by decide +kernel)
end P24.Ang
