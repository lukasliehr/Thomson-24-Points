import P24.CrossBData

/-! Checks of the triples, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossB
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem cell0_001 : keyB tab 0 0 0 0 0 0 1 (Ck 0) ⟨10, 222, 176, 0x40000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 0 (.split 1 (.split 2 .pos (.split 2 (.split 2 (.split 0 (.split 1 .pos .pos) (.split 1 .pos .pos)) .pos) .pos)) (.split 0 (.skip 0) .pos)) (.split 1 (.split 1 (.split 0 .pos .pos) .pos) .pos)) = true := by decide +kernel
end P24.Sep.CrossB
