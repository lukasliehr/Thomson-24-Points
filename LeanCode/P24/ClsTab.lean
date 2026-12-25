import T24.Data.Classes
set_option Elab.async false
/-! # The labels of the stored class certificates: one label per degree, or two for the degree 5 (and 6) -/
namespace P24.Class
theorem cls_shape : ∀ c, c ∈ T24.classes → c.ep < 2^40 ∧ c.em < 2^40 ∧ ((c.n = 4 ∧ c.dgs = 0x7654 ∧ c.fls = 0) ∨
    (c.n = 5 ∧ c.dgs = 0x76554 ∧ c.fls = 0x210) ∨ (c.n = 6 ∧ c.dgs = 0x766554 ∧ c.fls = 0x21210)) := by decide +kernel
end P24.Class
