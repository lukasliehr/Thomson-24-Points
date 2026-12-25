import T24.Price.Tabs
set_option Elab.async false
/-! Kernel checks of the price tables [6, 18, 20]. -/
namespace T24.Price
set_option maxRecDepth 100000
theorem compl_6 : compl tb6 = 1 := by decide +kernel
theorem pairs_6 : pairsOK tb6 = 1 := by decide +kernel
theorem faces_6 : facesOK tb6 = 1 := by decide +kernel
theorem compl_18 : compl tb18 = 1 := by decide +kernel
theorem pairs_18 : pairsOK tb18 = 1 := by decide +kernel
theorem faces_18 : facesOK tb18 = 1 := by decide +kernel
theorem compl_20 : compl tb20 = 1 := by decide +kernel
theorem pairs_20 : pairsOK tb20 = 1 := by decide +kernel
theorem faces_20 : facesOK tb20 = 1 := by decide +kernel
end T24.Price
