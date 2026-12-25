import P24.AngFitDef
import T24.Ang.F073
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl500 : Closed box500 := closed_of (by decide +kernel) go500 (by decide +kernel)
end P24.Ang
