import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [3, 8, 17, 23]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_3 : compl tb3 = 1 := by decide +kernel
theorem pairs_3 : pairsOK tb3 = 1 := by decide +kernel
theorem faces_3 : facesOK tb3 = 1 := by decide +kernel
theorem compl_8 : compl tb8 = 1 := by decide +kernel
theorem pairs_8 : pairsOK tb8 = 1 := by decide +kernel
theorem faces_8 : facesOK tb8 = 1 := by decide +kernel
theorem compl_17 : compl tb17 = 1 := by decide +kernel
theorem pairs_17 : pairsOK tb17 = 1 := by decide +kernel
theorem faces_17 : facesOK tb17 = 1 := by decide +kernel
theorem compl_23 : compl tb23 = 1 := by decide +kernel
theorem pairs_23 : pairsOK tb23 = 1 := by decide +kernel
theorem faces_23 : facesOK tb23 = 1 := by decide +kernel
end T24.Price
