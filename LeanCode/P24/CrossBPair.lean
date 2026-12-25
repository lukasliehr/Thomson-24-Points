import P24.CrossBData

/-! Checks of the pairs, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossB
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem half00 : (shapeOk 5 14 (tab.hf 0 0) && halfOk (tab.hf 0 0) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair0 : pairOk 5 (tab.hf 0 0) (tab.hf 0 0) (pl 32 14 0x818093387826a1c092ef90c9651ff17d9915c4f57064de02872af4a97e85511e817c204b820333b584162ffd88795d50938b5057c39cc254) (Plan.add (mix (Cross.mul 0) (tab.al 0) 5) sh0) (Plan.hp rows 0 0) 128 [64,128] [128] [8,16,32,48,52,54,55,56,64,96,128] = true := by decide +kernel
theorem half10 : (shapeOk 5 14 (tab.hf 1 0) && halfOk (tab.hf 1 0) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair1 : pairOk 5 (tab.hf 1 0) (tab.hf 1 0) (pl 32 14 0x8001f0ff7ff6fe65801539e07fe3ee53801bde6b7ff429e080117bc08018031680418d6880a5d85a81b288a084ab0f868e43e46ec1634bba) (Plan.add (mix (Cross.mul 1) (tab.al 1) 5) sh1) (Plan.hp rows 0 0) 1 [1] [1] [1] = true := by decide +kernel
theorem half20 : (shapeOk 5 14 (tab.hf 2 0) && halfOk (tab.hf 2 0) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem half21 : (shapeOk 5 14 (tab.hf 2 1) && halfOk (tab.hf 2 1) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem pair2 : pairOk 5 (tab.hf 2 0) (tab.hf 2 1) (pl 40 14 0x806eaa95967d953ffcc7860d4fce44771f8f0c87886f411afd7a9520198182652d49887f480efd648026f760e07ffd93f45a80042eb09a80064af0d5800b99a89f801fffffd1) (Plan.add (mix (Cross.mul 2) (tab.al 2) 5) sh2) (Plan.hp rows 0 1) 32 [8,16,24,28,30,31,32] [32] [4,8,16,24,28,32] = true := by decide +kernel
theorem half30 : (shapeOk 5 14 (tab.hf 3 0) && halfOk (tab.hf 3 0) 32 [4,6,8,16,32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half31 : (shapeOk 5 14 (tab.hf 3 1) && halfOk (tab.hf 3 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair3 : pairOk 5 (tab.hf 3 0) (tab.hf 3 1) (pl 40 14 0x8014178b7a7f92b20d0e810d147d5f7e7ac8b506816e4b6b587f172624728066f59f337fe25f23f680080381a980024c8b4d8005740d5d8009db1d83801406b64c803d0587eb) (Plan.add (mix (Cross.mul 2) (tab.al 3) 5) sh3) (Plan.hp rows 0 1) 16 [4,8,12,14,15,16] [16] [8,16] = true := by decide +kernel
theorem half41 : (shapeOk 5 14 (tab.hf 4 1) && halfOk (tab.hf 4 1) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem pair4 : pairOk 5 (tab.hf 4 1) (tab.hf 4 1) (pl 40 14 0x806eaa95967d953ffcc7860d4fce44771f8f0c87886f411afd7a9520198182652d49887f480efd648026f760e07ffd93f45a80042eb09a80064af0d5800b99a89f801fffffd1) (Plan.add (mix (Cross.mul 3) (tab.al 4) 5) sh4) (Plan.hp rows 1 1) 32 [8,16,24,28,30,31,32] [32] [2,4,8,16,24,28,32] = true := by decide +kernel
theorem half51 : (shapeOk 5 14 (tab.hf 5 1) && halfOk (tab.hf 5 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair5 : pairOk 5 (tab.hf 5 1) (tab.hf 5 1) (pl 40 14 0x8014178b7a7f92b20d0e810d147d5f7e7ac8b506816e4b6b587f172624728066f59f337fe25f23f680080381a980024c8b4d8005740d5d8009db1d83801406b64c803d0587eb) (Plan.add (mix (Cross.mul 3) (tab.al 5) 5) sh5) (Plan.hp rows 1 1) 16 [4,8,12,14,15,16] [16] [8,16] = true := by decide +kernel
end P24.Sep.CrossB
