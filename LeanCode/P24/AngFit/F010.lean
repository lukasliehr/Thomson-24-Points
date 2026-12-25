import P24.AngFitDef
import T24.Ang.F010
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.Ang
theorem cl80 : Closed box80 := closed_of (by decide +kernel) go80 (by decide +kernel)
theorem cl81 : Closed box81 := closed_of (by decide +kernel) go81 (by decide +kernel)
theorem cl82 : Closed box82 := closed_of (by decide +kernel) go82 (by decide +kernel)
theorem cl83 : Closed box83 := closed_of (by decide +kernel) go83 (by decide +kernel)
theorem cl84 : Closed box84 := closed_of (by decide +kernel) go84 (by decide +kernel)
theorem cl85 : Closed box85 := closed_of (by decide +kernel) go85 (by decide +kernel)
theorem cl86 : Closed box86 := closed_of (by decide +kernel) go86 (by decide +kernel)
theorem cl87 : Closed box87 := closed_of (by decide +kernel) go87 (by decide +kernel)
end P24.Ang
