import P24.SepFarData

/-! Data and kernel checks, written by `work/sep/g09.py`. -/
namespace P24.Sep.Far
open CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false
theorem half00 : (shapeOk 5 13 (tab.hf 0 0) && halfOk (tab.hf 0 0) 4 [4] [4] [4] [1,2,3,4] [1,2,3,4]) = true := by decide +kernel
theorem half10 : (shapeOk 5 13 (tab.hf 1 0) && halfOk (tab.hf 1 0) 32 [16,24,28,30,31,32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair1 : pairOk 5 (tab.hf 1 0) (tab.hf 1 1) (pl 32 14 0x839a0bfa6cb18734af250da13c494396bf79900357e8a5a091d6e1417b28bf8481cf4d078132e1d38273abe684afe4e58a00006c9ffffffd) (Plan.add (mix (Mark.mul 1) (tab.al 1) 3) sh1) (Plan.hp rows 0 1) 16 [8,12,16] [16] [1,2,4,8,12,14,15,16] = true := by decide +kernel
theorem half21 : (shapeOk 5 13 (tab.hf 2 1) && halfOk (tab.hf 2 1) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem half30 : (shapeOk 5 13 (tab.hf 3 0) && halfOk (tab.hf 3 0) 32 [32] [32] [32] [8,16,24,28,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair3 : pairOk 5 (tab.hf 3 0) (tab.hf 3 1) (pl 32 14 0x813a62e979a0d5478f53c7896a514682943a6501737c4ac885d69a747ef8f9778184673d82498af884b394f889f2fa969768f808d29fa72c) (Plan.add (mix (Mark.mul 1) (tab.al 3) 3) sh3) (Plan.hp rows 0 1) 8 [4,6,7,8] [8] [4,8] = true := by decide +kernel
theorem pair4 : pairOk 5 (tab.hf 4 1) (tab.hf 4 1) (pl 32 14 0x839a0bfa6cb18734af250da13c494396bf79900357e8a5a091d6e1417b28bf8481cf4d078132e1d38273abe684afe4e58a00006c9ffffffd) (Plan.add (mix (Mark.mul 2) (tab.al 4) 3) sh4) (Plan.hp rows 1 1) 8 [4,6,8] [8] [2,4,6,7,8] = true := by decide +kernel
theorem pair5 : pairOk 5 (tab.hf 5 1) (tab.hf 5 1) (pl 32 14 0x827c2ae172da377a9fe5bb7d5276ee44aa928f62654ba2b88c06b0f07d0b7f8581b3f1d281c2e9598388bff7870de3c38fad3ebeb4417add) (Plan.add (mix (Mark.mul 2) (tab.al 5) 3) sh5) (Plan.hp rows 1 1) 4 [2,3,4] [4] [1,2,3,4] = true := by decide +kernel
theorem pair6 : pairOk 5 (tab.hf 6 1) (tab.hf 6 1) (pl 32 14 0x813a62e979a0d5478f53c7896a514682943a6501737c4ac885d69a747ef8f9778184673d82498af884b394f889f2fa969768f808d29fa72c) (Plan.add (mix (Mark.mul 2) (tab.al 6) 3) sh6) (Plan.hp rows 1 1) 16 [8,12,14,16] [16] [8,12,14,15,16] = true := by decide +kernel
end P24.Sep.Far
