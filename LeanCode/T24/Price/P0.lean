import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [2, 31]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_2 : compl tb2 = 1 := by decide +kernel
theorem pairs_2 : pairsOK tb2 = 1 := by decide +kernel
theorem faces_2 : facesOK tb2 = 1 := by decide +kernel
theorem compl_31 : compl tb31 = 1 := by decide +kernel
theorem pairs_31 : pairsOK tb31 = 1 := by decide +kernel
theorem faces_31 : facesOK tb31 = 1 := by decide +kernel
end T24.Price
