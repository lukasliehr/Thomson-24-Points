import P24.AngFitDef
import T24.Ang.F040
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl293 : Closed box293 := closed_of (by decide +kernel) go293 (by decide +kernel)
end P24.Ang
