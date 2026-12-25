import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [12, 24, 25]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_12 : compl tb12 = 1 := by decide +kernel
theorem pairs_12 : pairsOK tb12 = 1 := by decide +kernel
theorem faces_12 : facesOK tb12 = 1 := by decide +kernel
theorem compl_24 : compl tb24 = 1 := by decide +kernel
theorem pairs_24 : pairsOK tb24 = 1 := by decide +kernel
theorem faces_24 : facesOK tb24 = 1 := by decide +kernel
theorem compl_25 : compl tb25 = 1 := by decide +kernel
theorem pairs_25 : pairsOK tb25 = 1 := by decide +kernel
theorem faces_25 : facesOK tb25 = 1 := by decide +kernel
end T24.Price
