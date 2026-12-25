import P24.CrossCData

/-! Checks of the triples, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossC
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem cell0_001 : keyB tab 0 0 0 0 0 0 1 (Ck 0) ⟨10, 219, 173, 0x8000000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 0 (.split 1 .pos .pos) (.split 1 .pos .pos)) = true := by decide +kernel
end P24.Sep.CrossC
