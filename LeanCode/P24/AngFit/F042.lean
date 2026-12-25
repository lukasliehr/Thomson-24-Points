import P24.AngFitDef
import T24.Ang.F042
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl296 : Closed box296 := closed_of (by decide +kernel) go296 (by decide +kernel)
theorem cl297 : Closed box297 := closed_of (by decide +kernel) go297 (by decide +kernel)
end P24.Ang
