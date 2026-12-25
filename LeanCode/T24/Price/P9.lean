import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [4, 11, 19, 22]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_4 : compl tb4 = 1 := by decide +kernel
theorem pairs_4 : pairsOK tb4 = 1 := by decide +kernel
theorem faces_4 : facesOK tb4 = 1 := by decide +kernel
theorem compl_11 : compl tb11 = 1 := by decide +kernel
theorem pairs_11 : pairsOK tb11 = 1 := by decide +kernel
theorem faces_11 : facesOK tb11 = 1 := by decide +kernel
theorem compl_19 : compl tb19 = 1 := by decide +kernel
theorem pairs_19 : pairsOK tb19 = 1 := by decide +kernel
theorem faces_19 : facesOK tb19 = 1 := by decide +kernel
theorem compl_22 : compl tb22 = 1 := by decide +kernel
theorem pairs_22 : pairsOK tb22 = 1 := by decide +kernel
theorem faces_22 : facesOK tb22 = 1 := by decide +kernel
end T24.Price
