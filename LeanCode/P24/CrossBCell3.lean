import P24.CrossBData

/-! Checks of the triples, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossB
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem cell2_122 : keyB tab 2 0 0 1 1 2 2 (Ck 2) ⟨10, 239, 193, 0x800000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 1 (.split 2 (.split 1 (.split 2 (.split 1 .pos .pos) .pos) .pos) (.split 2 (.skip 1) (.split 1 (.skip 1) .pos))) (.split 2 (.split 1 (.split 2 .pos .pos) (.split 2 .pos .pos)) (.split 1 (.split 2 .pos .pos) (.split 2 .pos .pos)))) = true := by decide +kernel
theorem cell2_123 : keyB tab 2 0 0 1 1 2 3 (Ck 2) ⟨10, 237, 181, 0x800000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 1 (.split 2 (.split 1 .pos (.split 2 (.split 0 .pos (.split 0 (.split 0 (.split 1 (.split 0 (.split 2 (.mul 1 0 0 0 0 0 1144470 0 0) .pos) .pos) (.split 0 (.split 0 (.split 1 .pos (.split 2 (.mul 1 0 0 0 0 0 0 0 897994) .pos)) .pos) .pos)) .pos) .pos)) .pos)) (.split 1 .pos .pos)) (.split 2 (.mul 1 398241 0 170350 0 0 0 0 0) (.split 1 (.mul 1 294374 294374 294374 294374 294374 294374 294374 294374) (.split 0 .pos (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 0 (.split 2 .pos (.mul 1 0 437757 0 0 0 314536 0 0)) .pos) .pos) .pos) .pos) .pos) .pos))))) = true := by decide +kernel
theorem cell2_133 : keyB tab 2 0 0 1 1 3 3 (Ck 2) ⟨10, 219, 173, 0x8000000000000000000000000000000000000000000000, 0x200000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  .pos = true := by decide +kernel
end P24.Sep.CrossB
