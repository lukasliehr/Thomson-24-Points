import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [0, 7, 16, 21]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_0 : compl tb0 = 1 := by decide +kernel
theorem pairs_0 : pairsOK tb0 = 1 := by decide +kernel
theorem faces_0 : facesOK tb0 = 1 := by decide +kernel
theorem compl_7 : compl tb7 = 1 := by decide +kernel
theorem pairs_7 : pairsOK tb7 = 1 := by decide +kernel
theorem faces_7 : facesOK tb7 = 1 := by decide +kernel
theorem compl_16 : compl tb16 = 1 := by decide +kernel
theorem pairs_16 : pairsOK tb16 = 1 := by decide +kernel
theorem faces_16 : facesOK tb16 = 1 := by decide +kernel
theorem compl_21 : compl tb21 = 1 := by decide +kernel
theorem pairs_21 : pairsOK tb21 = 1 := by decide +kernel
theorem faces_21 : facesOK tb21 = 1 := by decide +kernel
end T24.Price
