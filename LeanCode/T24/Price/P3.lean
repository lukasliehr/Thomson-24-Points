import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [10, 27, 29]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_10 : compl tb10 = 1 := by decide +kernel
theorem pairs_10 : pairsOK tb10 = 1 := by decide +kernel
theorem faces_10 : facesOK tb10 = 1 := by decide +kernel
theorem compl_27 : compl tb27 = 1 := by decide +kernel
theorem pairs_27 : pairsOK tb27 = 1 := by decide +kernel
theorem faces_27 : facesOK tb27 = 1 := by decide +kernel
theorem compl_29 : compl tb29 = 1 := by decide +kernel
theorem pairs_29 : pairsOK tb29 = 1 := by decide +kernel
theorem faces_29 : facesOK tb29 = 1 := by decide +kernel
end T24.Price
