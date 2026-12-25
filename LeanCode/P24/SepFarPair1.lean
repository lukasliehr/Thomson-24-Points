import P24.SepFarData

/-! Data and kernel checks, written by `work/sep/g09.py`. -/
namespace P24.Sep.Far
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem pair0 : pairOk 5 (tab.hf 0 0) (tab.hf 0 0) (pl 32 14 0x800003277ffff44f80001eb67fffe5bc8000444c800064df8001a54d80058db4801371788045329a80fd55b083cdd5f5903f6f23e81893f5) (Plan.add (mix (Mark.mul 0) (tab.al 0) 3) sh0) (Plan.hp rows 0 0) 1 [1] [1] [1] = true := by decide +kernel
theorem half11 : (shapeOk 5 13 (tab.hf 1 1) && halfOk (tab.hf 1 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half20 : (shapeOk 5 13 (tab.hf 2 0) && halfOk (tab.hf 2 0) 32 [16,20,22,24,32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair2 : pairOk 5 (tab.hf 2 0) (tab.hf 2 1) (pl 32 14 0x827c2ae172da377a9fe5bb7d5276ee44aa928f62654ba2b88c06b0f07d0b7f8581b3f1d281c2e9598388bff7870de3c38fad3ebeb4417add) (Plan.add (mix (Mark.mul 1) (tab.al 2) 3) sh2) (Plan.hp rows 0 1) 4 [2,3,4] [4] [1,2,3,4] = true := by decide +kernel
theorem half31 : (shapeOk 5 13 (tab.hf 3 1) && halfOk (tab.hf 3 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half41 : (shapeOk 5 13 (tab.hf 4 1) && halfOk (tab.hf 4 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half51 : (shapeOk 5 13 (tab.hf 5 1) && halfOk (tab.hf 5 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half61 : (shapeOk 5 13 (tab.hf 6 1) && halfOk (tab.hf 6 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
end P24.Sep.Far
