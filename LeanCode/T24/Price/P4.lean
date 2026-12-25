import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [9, 28, 30]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_9 : compl tb9 = 1 := by decide +kernel
theorem pairs_9 : pairsOK tb9 = 1 := by decide +kernel
theorem faces_9 : facesOK tb9 = 1 := by decide +kernel
theorem compl_28 : compl tb28 = 1 := by decide +kernel
theorem pairs_28 : pairsOK tb28 = 1 := by decide +kernel
theorem faces_28 : facesOK tb28 = 1 := by decide +kernel
theorem compl_30 : compl tb30 = 1 := by decide +kernel
theorem pairs_30 : pairsOK tb30 = 1 := by decide +kernel
theorem faces_30 : facesOK tb30 = 1 := by decide +kernel
end T24.Price
