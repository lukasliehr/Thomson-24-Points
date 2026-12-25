import P24.AngFitDef
import T24.Ang.F075
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl502 : Closed box502 := closed_of (by decide +kernel) go502 (by decide +kernel)
end P24.Ang
