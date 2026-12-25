import P24.AngFitDef
import T24.Ang.F062
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl429 : Closed box429 := closed_of (by decide +kernel) go429 (by decide +kernel)
theorem cl430 : Closed box430 := closed_of (by decide +kernel) go430 (by decide +kernel)
theorem cl431 : Closed box431 := closed_of (by decide +kernel) go431 (by decide +kernel)
end P24.Ang
