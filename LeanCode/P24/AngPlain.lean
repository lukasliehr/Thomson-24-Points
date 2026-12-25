import P24.AngCheck
import T24.AngLink

/-! # The graphs with one case: edge numbers and marks -/
namespace P24.Ang
set_option Elab.async false
set_option maxRecDepth 100000
theorem plainsOK : (T24.plains.all fun p => edgOK (T24.Ang.Root.A (T24.Ang.Box.R p.2)) (T24.Ang.Box.E p.2) &&
    (marks (T24.Ang.Root.F (T24.Ang.Box.R p.2))).isEmpty) = true := by decide +kernel
end P24.Ang
