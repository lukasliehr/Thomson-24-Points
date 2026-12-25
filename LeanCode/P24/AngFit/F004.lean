import P24.AngFitDef
import T24.Ang.F004
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl32 : Closed box32 := closed_of (by decide +kernel) go32 (by decide +kernel)
theorem cl33 : Closed box33 := closed_of (by decide +kernel) go33 (by decide +kernel)
theorem cl34 : Closed box34 := closed_of (by decide +kernel) go34 (by decide +kernel)
theorem cl35 : Closed box35 := closed_of (by decide +kernel) go35 (by decide +kernel)
theorem cl36 : Closed box36 := closed_of (by decide +kernel) go36 (by decide +kernel)
theorem cl37 : Closed box37 := closed_of (by decide +kernel) go37 (by decide +kernel)
theorem cl38 : Closed box38 := closed_of (by decide +kernel) go38 (by decide +kernel)
theorem cl39 : Closed box39 := closed_of (by decide +kernel) go39 (by decide +kernel)
end P24.Ang
