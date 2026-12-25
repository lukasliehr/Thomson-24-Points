import P24.CountData
import P24.CountProg

/-! Checks of the halves, pairs and polynomials for 1/|x-y|, written by `work/count/gen17.py`. -/
namespace P24.Count.Dat
open P24.Sep CAP.Bernstein
set_option maxRecDepth 100000
set_option Elab.async false

theorem half0 : (shapeOk tab.K tab.R (tab.hf 0 0) && halfOk (tab.hf 0 0) 32 [32] [32] [32] [8,16,24,28,30,32] [8,16,24,28,30,31,32]) = true := by decide +kernel
theorem pair0 : pairOk tab.K (tab.hf 0 0) (tab.hf 0 0) (pl 32 14 0x822d19a1748e6b919baf85725896af65a4d02ac168feb31c8a728f3d7d9c3d1a81c535fb821eb88c8444fd1888af25f893a79defc2b98032) (Plan.add (mix (mulE 0) (tab.al 0) 2) []) (Plan.hp rows 0 0) 4 [2,3,4] [4] [4] = true := by decide +kernel
theorem half1 : (shapeOk tab.K tab.R (tab.hf 1 0) && halfOk (tab.hf 1 0) 16 [8,9,10,12,16] [16] [16] [16] [16]) = true := by decide +kernel
theorem pair1 : pairOk tab.K (tab.hf 1 0) (tab.hf 1 0) (pl 32 14 0x800000037ffffff5800000297ffffffc80000106800003e2800013a2800060328001df4180097f5380318f0c810f893686751261baf77e23) (Plan.add (mix (mulE 1) (tab.al 1) 2) []) (Plan.hp rows 0 0) 16 [16] [16] [8,9,10,12,16] = true := by decide +kernel
theorem half2 : (shapeOk tab.K tab.R (tab.hf 2 0) && halfOk (tab.hf 2 0) 16 [8,16] [16] [16] [4,8,12,14,16] [4,8,12,14,15,16]) = true := by decide +kernel
theorem pair2 : pairOk tab.K (tab.hf 2 0) (tab.hf 2 0) (pl 32 14 0x8043828a7ea57f01833e1a577b6fb5c58441d15d7d64b0b881417a967fdb2c7480770d1180cab76481aa17a083a145ef88ccccd49ffffffe) (Plan.add (mix (mulE 2) (tab.al 2) 2) []) (Plan.hp rows 0 0) 8 [8] [8] [1,2,4,6,7,8] = true := by decide +kernel
theorem half3 : (shapeOk tab.K tab.R (tab.hf 3 0) && halfOk (tab.hf 3 0) 4 [4] [4] [4] [1,2,3,4] [1,2,3,4]) = true := by decide +kernel
theorem pair3 : pairOk tab.K (tab.hf 3 0) (tab.hf 3 0) (pl 32 14 0x800ad3f77fcafd3d807d65d57f53d58880a28d1f7fa4b49b803bcf0f8018f2b1805674bf80be6f5d81bdf3b984468c598ba9225bafb3e99d) (Plan.add (mix (mulE 3) (tab.al 3) 2) []) (Plan.hp rows 0 0) 2 [2] [2] [1,2] = true := by decide +kernel
theorem cf0 : cfOk (tab.hf 0 0) (hin.p 0) (Int.ofNat hin.ε) 4 [4] [2,4] [2,3,4] = true := by decide +kernel
theorem cf1 : cfOk (tab.hf 1 0) (hin.p 1) (Int.ofNat hin.ε) 1 [1] [1] [1] = true := by decide +kernel
end P24.Count.Dat
