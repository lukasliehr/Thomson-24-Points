import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [5, 13, 26]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_5 : compl tb5 = 1 := by decide +kernel
theorem pairs_5 : pairsOK tb5 = 1 := by decide +kernel
theorem faces_5 : facesOK tb5 = 1 := by decide +kernel
theorem compl_13 : compl tb13 = 1 := by decide +kernel
theorem pairs_13 : pairsOK tb13 = 1 := by decide +kernel
theorem faces_13 : facesOK tb13 = 1 := by decide +kernel
theorem compl_26 : compl tb26 = 1 := by decide +kernel
theorem pairs_26 : pairsOK tb26 = 1 := by decide +kernel
theorem faces_26 : facesOK tb26 = 1 := by decide +kernel
end T24.Price
