import P24.AngFitDef
import T24.Ang.F020
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl160 : Closed box160 := closed_of (by decide +kernel) go160 (by decide +kernel)
theorem cl161 : Closed box161 := closed_of (by decide +kernel) go161 (by decide +kernel)
theorem cl162 : Closed box162 := closed_of (by decide +kernel) go162 (by decide +kernel)
theorem cl163 : Closed box163 := closed_of (by decide +kernel) go163 (by decide +kernel)
theorem cl164 : Closed box164 := closed_of (by decide +kernel) go164 (by decide +kernel)
end P24.Ang
