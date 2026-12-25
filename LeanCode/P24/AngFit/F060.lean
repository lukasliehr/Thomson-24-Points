import P24.AngFitDef
import T24.Ang.F060
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl418 : Closed box418 := closed_of (by decide +kernel) go418 (by decide +kernel)
theorem cl419 : Closed box419 := closed_of (by decide +kernel) go419 (by decide +kernel)
theorem cl420 : Closed box420 := closed_of (by decide +kernel) go420 (by decide +kernel)
theorem cl421 : Closed box421 := closed_of (by decide +kernel) go421 (by decide +kernel)
end P24.Ang
