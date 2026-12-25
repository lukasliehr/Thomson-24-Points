import P24.SepLow

/-! Data and kernel checks, written by `work/sep/a09.py`. -/
namespace P24.Sep.Near
set_option maxRecDepth 100000
set_option Elab.async false
def rows : List (List (List ℤ)) := [[[26610727,27436081], [-610,592]], [[21681514,23061649], [-750,705]], [[16763829,18690456], [-910,816]], [[12192888,14383551], [-1223,1037]], [[8082288,10408466], [-1085,842]], [[4739129,6690408], [-1308,926]], [[2033289,3651883], [-1790,997]], [[-3376,511]], [[-1881,51]], [[-1677426,-831287], [916,-1849]], [[1078891,1742899], [-1134,702]], [[954093,1322638], [-922,665]], [[401176,1154918], [-1392,484]]]
def Ck : ℕ → ℤ := fun k => [1243113586797250560, 1014088872024689152, 1022169614569932800].getD k 0
theorem low00 : lowOk (870) 80 (pl 40 14 0x800a26a7e47fc9da33548083e4c1507f42fea8cc80b0fb2dce7f907c7b868031cd0e3e7ff2e36d4c8005aaad3b80048b16f580092b74228011d2c88580269eabe8807d83aae2) (Plan.hp rows 0 0) (Ck 0) 64 [16,32,48,56,60,62,63,64] [64] [64] = true := by decide +kernel
theorem low01 : lowOk (950) 35 (pl 40 14 0x81281d9fa57997a766228ff29231ef68b90c7487960a01126b71e489a6b5863af8410e7e259f8a2b80692f1aeb8000c55abc8016a746f6802526778d8046d5ea9f80ca62c169) (Plan.hp rows 0 0) (Ck 0) 32 [8,16,24,28,30,31,32] [32] [32] = true := by decide +kernel
theorem low02 : lowOk (985) 15 (pl 40 1 0x817181116d) (Plan.hp rows 0 0) (Ck 0) 1 [1] [1] [1] = true := by decide +kernel
theorem low10 : lowOk (-1000) 1200 (pl 32 14 0x8185924977f2e31e9388781d641d88509a11fa366fa59964875d4e337e30bd39810af5e081142033822a0b3c8451e088899999c59ffffffd) (Plan.hp rows 0 1) (Ck 1) 16 [8,16] [16] [1,2,4,8,12,16] = true := by decide +kernel
theorem low11 : lowOk (200) 450 (pl 32 14 0x80a639e37ca3d11088130634749787a48aa44b3e796e72368315e2917f7f71b380dfbe2b815ce4ae82d0d7158600d98b8e3af1b3b298b073) (Plan.hp rows 0 1) (Ck 1) 2 [1,2] [2] [2] = true := by decide +kernel
theorem low12 : lowOk (650) 210 (pl 32 14 0x83a340fc6cc0ff76aeb168663d57cc71be51db8758e89681919abdf77bac9843827e28558294111e852c6b0f8a538d4496f2ca0ccc7ea020) (Plan.hp rows 0 1) (Ck 1) 4 [2,3,4] [4] [1,2,4] = true := by decide +kernel
theorem low13 : lowOk (860) 90 (pl 40 14 0x80191984787f784acd5a814cebdab47e1fde382381c30f866f7ee1ff35f5807eb354367fdc3fa3b8800ad81cf08004abe753800a1dbe868012bdb1568026e05b368078f2d978) (Plan.hp rows 0 1) (Ck 1) 8 [2,4,6,7,8] [8] [8] = true := by decide +kernel
theorem low14 : lowOk (950) 35 (pl 40 14 0x81281d9fa57997a766228ff29231ef68b90c7487960a01126b71e489a6b5863af8410e7e259f8a2b80692f1aeb8000c55abc8016a746f6802526778d8046d5ea9f80ca62c169) (Plan.hp rows 0 1) (Ck 1) 32 [8,16,24,28,30,31,32] [32] [32] = true := by decide +kernel
theorem low15 : lowOk (985) 15 (pl 40 1 0x817181116d) (Plan.hp rows 0 1) (Ck 1) 1 [1] [1] [1] = true := by decide +kernel
theorem low20 : lowOk (-1000) 1200 (pl 32 14 0x8185924977f2e31e9388781d641d88509a11fa366fa59964875d4e337e30bd39810af5e081142033822a0b3c8451e088899999c59ffffffd) (Plan.hp rows 1 1) (Ck 2) 32 [16,32] [32] [2,3,4,8,16,24,32] = true := by decide +kernel
theorem low21 : lowOk (200) 450 (pl 32 14 0x80a639e37ca3d11088130634749787a48aa44b3e796e72368315e2917f7f71b380dfbe2b815ce4ae82d0d7158600d98b8e3af1b3b298b073) (Plan.hp rows 1 1) (Ck 2) 2 [1,2] [2] [2] = true := by decide +kernel
theorem low22 : lowOk (650) 210 (pl 32 14 0x83a340fc6cc0ff76aeb168663d57cc71be51db8758e89681919abdf77bac9843827e28558294111e852c6b0f8a538d4496f2ca0ccc7ea020) (Plan.hp rows 1 1) (Ck 2) 16 [8,12,16] [16] [4,5,6,8,16] = true := by decide +kernel
theorem low23 : lowOk (860) 90 (pl 40 14 0x80191984787f784acd5a814cebdab47e1fde382381c30f866f7ee1ff35f5807eb354367fdc3fa3b8800ad81cf08004abe753800a1dbe868012bdb1568026e05b368078f2d978) (Plan.hp rows 1 1) (Ck 2) 8 [2,4,6,7,8] [8] [8] = true := by decide +kernel
theorem low24 : lowOk (950) 35 (pl 40 14 0x81281d9fa57997a766228ff29231ef68b90c7487960a01126b71e489a6b5863af8410e7e259f8a2b80692f1aeb8000c55abc8016a746f6802526778d8046d5ea9f80ca62c169) (Plan.hp rows 1 1) (Ck 2) 32 [8,16,24,28,30,31,32] [32] [32] = true := by decide +kernel
theorem low25 : lowOk (985) 15 (pl 40 1 0x817181116d) (Plan.hp rows 1 1) (Ck 2) 1 [1] [1] [1] = true := by decide +kernel
theorem final : 446694148104 * 2^60 ≤ 10^9 * (552 * Ck 0 + 1012 * (Ck 1 - Ck 0) + 462 * (Ck 2 - 2 * Ck 1 + Ck 0) - (2 * (Plan.hp rows 0 0).sum + 22 * (Plan.hp rows 1 1).sum)) := by decide +kernel
end P24.Sep.Near
