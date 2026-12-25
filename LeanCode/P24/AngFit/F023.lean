import P24.AngFitDef
import T24.Ang.F023
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl179 : Closed box179 := closed_of (by decide +kernel) go179 (by decide +kernel)
theorem cl180 : Closed box180 := closed_of (by decide +kernel) go180 (by decide +kernel)
end P24.Ang
