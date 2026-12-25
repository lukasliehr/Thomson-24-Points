import P24.AngFitDef
import T24.Ang.F001
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl8 : Closed box8 := closed_of (by decide +kernel) go8 (by decide +kernel)
theorem cl9 : Closed box9 := closed_of (by decide +kernel) go9 (by decide +kernel)
theorem cl10 : Closed box10 := closed_of (by decide +kernel) go10 (by decide +kernel)
theorem cl11 : Closed box11 := closed_of (by decide +kernel) go11 (by decide +kernel)
theorem cl12 : Closed box12 := closed_of (by decide +kernel) go12 (by decide +kernel)
theorem cl13 : Closed box13 := closed_of (by decide +kernel) go13 (by decide +kernel)
theorem cl14 : Closed box14 := closed_of (by decide +kernel) go14 (by decide +kernel)
theorem cl15 : Closed box15 := closed_of (by decide +kernel) go15 (by decide +kernel)
end P24.Ang
