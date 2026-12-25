import P24.CrossCData

/-! Checks of the triples, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossC
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem cell1_022 : keyB tab 1 0 0 1 0 2 2 (Ck 1) ⟨10, 251, 193, 0x800000000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 .pos .pos) (.split 2 .pos .pos)) (.split 1 (.split 2 .pos .pos) .pos)) (.split 2 (.skip 1) (.split 1 (.skip 1) (.split 0 .pos .pos)))) (.split 2 (.split 1 (.split 2 (.mul 1 0 378337 500448 1527450 69537 963064 2556127 3201985) (.split 1 (.split 0 (.mul 1 607301 0 19697 1235938 0 0 0 381048) (.mul 1 564157 0 51105 509587 0 0 0 0)) (.split 0 (.mul 1 425259 188630 0 0 0 0 0 0) (.mul 1 216719 0 0 0 0 0 0 0)))) (.split 2 (.split 0 (.mul 1 0 0 0 0 203250 517930 0 0) (.mul 1 0 0 0 0 212148 142110 0 0)) (.split 0 .pos .pos))) (.split 0 (.split 1 (.split 2 (.split 1 (.split 2 (.mul 1 0 0 0 0 0 0 1443286 0) (.mul 1 0 0 0 0 0 0 0 249098)) (.mul 1 0 0 39357 0 0 0 0 107543)) (.split 0 (.mul 1 44825 23505 0 200615 36882 0 0 375862) .pos)) (.split 2 (.split 0 (.mul 1 44825 23505 36882 0 0 200615 0 375862) .pos) .pos)) (.split 1 (.split 2 (.mul 1 0 0 0 0 0 0 51096 0) .pos) (.split 2 .pos .pos))))) = true := by decide +kernel
theorem cell1_023 : keyB tab 1 0 0 1 0 2 3 (Ck 1) ⟨10, 246, 181, 0x800000000000000000000000000000000000000000000000, 0x20000000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 1 (.split 2 (.split 0 (.split 1 (.split 0 (.split 2 (.mul 1 0 0 0 0 0 137112 0 0) .pos) .pos) (.split 0 (.mul 1 504104 0 0 0 417773 149190 0 1508471) (.mul 1 376103 0 0 0 0 0 0 0))) (.split 1 (.split 2 .pos .pos) (.split 2 .pos .pos))) (.split 1 (.split 0 .pos .pos) (.split 0 (.split 0 (.mul 1 145620 0 0 0 0 0 0 0) .pos) .pos))) (.split 1 (.mul 1 193917405 193917405 193917405 193917405 193917405 193917405 193917405 193917405) (.split 2 (.mul 1 0 0 35145 0 0 11205489 0 1508471) (.split 0 .pos .pos)))) = true := by decide +kernel
theorem cell1_033 : keyB tab 1 0 0 1 0 3 3 (Ck 1) ⟨10, 218, 172, 0x4000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000, 0xd8d726b7177a80000000000000⟩
  (.split 1 (.split 2 (.split 0 .pos .pos) (.split 0 (.split 0 (.split 1 (.skip 1) .pos) .pos) .pos)) (.split 2 (.split 0 (.split 0 (.split 2 (.split 0 .pos .pos) .pos) .pos) .pos) (.split 0 .pos .pos))) = true := by decide +kernel
end P24.Sep.CrossC
