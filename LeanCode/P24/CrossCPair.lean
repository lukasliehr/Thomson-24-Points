import P24.CrossCData

/-! Checks of the pairs, written by `work/cross/gen.py`. -/
namespace P24.Sep.CrossC
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem half00 : (shapeOk 5 15 (tab.hf 0 0) && halfOk (tab.hf 0 0) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair0 : pairOk 5 (tab.hf 0 0) (tab.hf 0 0) (pl 32 14 0x810c4abf7a8f42838d16f2966d7a752491479b06754e0a0284fba9cd7f1c4c838145e05b81e7cdc983e9af7288448eef936cd71bc4754000) (Plan.add (mix (Cross.mul 0) (tab.al 0) 5) sh0) (Plan.hp rows 0 0) 32 [16,32] [32] [4,8,16,24,25,26,28,32] = true := by decide +kernel
theorem half10 : (shapeOk 5 15 (tab.hf 1 0) && halfOk (tab.hf 1 0) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair1 : pairOk 5 (tab.hf 1 0) (tab.hf 1 0) (pl 32 14 0x8009f2cc7fcfc0188071f79d7f6468d48093b5747faf775b803a752a80216bab8068756080ecf03e82367cc9858c42a18f7495edc0957a1a) (Plan.add (mix (Cross.mul 1) (tab.al 1) 5) sh1) (Plan.hp rows 0 0) 2 [2] [2] [1,2] = true := by decide +kernel
theorem half20 : (shapeOk 5 15 (tab.hf 2 0) && halfOk (tab.hf 2 0) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem half21 : (shapeOk 5 15 (tab.hf 2 1) && halfOk (tab.hf 2 1) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem pair2 : pairOk 5 (tab.hf 2 0) (tab.hf 2 1) (pl 40 14 0x806eaa95967d953ffcc7860d4fce44771f8f0c87886f411afd7a9520198182652d49887f480efd648026f760e07ffd93f45a80042eb09a80064af0d5800b99a89f801fffffd1) (Plan.add (mix (Cross.mul 2) (tab.al 2) 5) sh2) (Plan.hp rows 0 1) 32 [8,16,24,28,30,31,32] [32] [4,8,16,24,28,32] = true := by decide +kernel
theorem half30 : (shapeOk 5 15 (tab.hf 3 0) && halfOk (tab.hf 3 0) 32 [4,5,6,8,16,32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half31 : (shapeOk 5 15 (tab.hf 3 1) && halfOk (tab.hf 3 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair3 : pairOk 5 (tab.hf 3 0) (tab.hf 3 1) (pl 40 14 0x8014178b7a7f92b20d0e810d147d5f7e7ac8b506816e4b6b587f172624728066f59f337fe25f23f680080381a980024c8b4d8005740d5d8009db1d83801406b64c803d0587eb) (Plan.add (mix (Cross.mul 2) (tab.al 3) 5) sh3) (Plan.hp rows 0 1) 16 [4,8,12,14,15,16] [16] [4,8,16] = true := by decide +kernel
theorem half41 : (shapeOk 5 15 (tab.hf 4 1) && halfOk (tab.hf 4 1) 32 [16,32] [32] [32] [16,24,28,32] [16,24,28,30,31,32]) = true := by decide +kernel
theorem pair4 : pairOk 5 (tab.hf 4 1) (tab.hf 4 1) (pl 40 14 0x806eaa95967d953ffcc7860d4fce44771f8f0c87886f411afd7a9520198182652d49887f480efd648026f760e07ffd93f45a80042eb09a80064af0d5800b99a89f801fffffd1) (Plan.add (mix (Cross.mul 3) (tab.al 4) 5) sh4) (Plan.hp rows 1 1) 32 [8,16,24,28,30,31,32] [32] [2,4,8,16,24,32] = true := by decide +kernel
theorem half51 : (shapeOk 5 15 (tab.hf 5 1) && halfOk (tab.hf 5 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair5 : pairOk 5 (tab.hf 5 1) (tab.hf 5 1) (pl 40 14 0x8014178b7a7f92b20d0e810d147d5f7e7ac8b506816e4b6b587f172624728066f59f337fe25f23f680080381a980024c8b4d8005740d5d8009db1d83801406b64c803d0587eb) (Plan.add (mix (Cross.mul 3) (tab.al 5) 5) sh5) (Plan.hp rows 1 1) 16 [4,8,12,14,15,16] [16] [8,16] = true := by decide +kernel
end P24.Sep.CrossC
