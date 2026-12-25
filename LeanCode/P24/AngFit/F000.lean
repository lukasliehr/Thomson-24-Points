import P24.AngFitDef
import T24.Ang.F000
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl0 : Closed box0 := closed_of (by decide +kernel) go0 (by decide +kernel)
theorem cl1 : Closed box1 := closed_of (by decide +kernel) go1 (by decide +kernel)
theorem cl2 : Closed box2 := closed_of (by decide +kernel) go2 (by decide +kernel)
theorem cl3 : Closed box3 := closed_of (by decide +kernel) go3 (by decide +kernel)
theorem cl4 : Closed box4 := closed_of (by decide +kernel) go4 (by decide +kernel)
theorem cl5 : Closed box5 := closed_of (by decide +kernel) go5 (by decide +kernel)
theorem cl6 : Closed box6 := closed_of (by decide +kernel) go6 (by decide +kernel)
theorem cl7 : Closed box7 := closed_of (by decide +kernel) go7 (by decide +kernel)
end P24.Ang
