import P24.AngFitDef
import T24.Ang.F034
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl255 : Closed box255 := closed_of (by decide +kernel) go255 (by decide +kernel)
theorem cl256 : Closed box256 := closed_of (by decide +kernel) go256 (by decide +kernel)
theorem cl257 : Closed box257 := closed_of (by decide +kernel) go257 (by decide +kernel)
theorem cl258 : Closed box258 := closed_of (by decide +kernel) go258 (by decide +kernel)
theorem cl259 : Closed box259 := closed_of (by decide +kernel) go259 (by decide +kernel)
theorem cl260 : Closed box260 := closed_of (by decide +kernel) go260 (by decide +kernel)
end P24.Ang
