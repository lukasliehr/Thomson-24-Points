import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [1, 14, 15, 32]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_1 : compl tb1 = 1 := by decide +kernel
theorem pairs_1 : pairsOK tb1 = 1 := by decide +kernel
theorem faces_1 : facesOK tb1 = 1 := by decide +kernel
theorem compl_14 : compl tb14 = 1 := by decide +kernel
theorem pairs_14 : pairsOK tb14 = 1 := by decide +kernel
theorem faces_14 : facesOK tb14 = 1 := by decide +kernel
theorem compl_15 : compl tb15 = 1 := by decide +kernel
theorem pairs_15 : pairsOK tb15 = 1 := by decide +kernel
theorem faces_15 : facesOK tb15 = 1 := by decide +kernel
theorem compl_32 : compl tb32 = 1 := by decide +kernel
theorem pairs_32 : pairsOK tb32 = 1 := by decide +kernel
theorem faces_32 : facesOK tb32 = 1 := by decide +kernel
end T24.Price
