import P24.CountMainDef
import P24.CountAreaData
import P24.CountPair
import P24.CountCell1
import P24.CountCell2
import P24.CountFace

/-! S17 from the generated data. -/
noncomputable section
namespace P24.Count
open P24.Sep P24.Count.Dat

theorem g0 : HalfGood tab.K tab.R (tab.hf 0 0) := half_of half0
theorem g1 : HalfGood tab.K tab.R (tab.hf 1 0) := half_of half1
theorem g2 : HalfGood tab.K tab.R (tab.hf 2 0) := half_of half2
theorem g3 : HalfGood tab.K tab.R (tab.hf 3 0) := half_of half3
theorem c0 : CfGood (tab.hf 0 0) (hin.p 0) hin.ε := cf_good g0.shape cf0
theorem c1 : CfGood (tab.hf 1 0) (hin.p 1) hin.ε := cf_good g1.shape cf1
theorem e22 : hin.ε ≤ 2^22 := by decide +kernel

theorem keys (s1 s2 s3 : ℕ) (a : s1 ≤ s2) (b : s2 ≤ s3) (c : 2 ≤ s3) (d : s3 < 4) : KeyOk tab 1 0 0 0 s1 s2 s3 CO := by
  have h : s2 ≤ 3 := by omega
  have h' : s1 ≤ 3 := by omega
  interval_cases s3 <;> interval_cases s2 <;> interval_cases s1
  exacts [key_ok cell_002, key_ok cell_012, key_ok cell_112, key_ok cell_022, key_ok cell_122, key_ok cell_222,
    key_ok cell_003, key_ok cell_013, key_ok cell_113, key_ok cell_023, key_ok cell_123, key_ok cell_223,
    key_ok cell_033, key_ok cell_133, key_ok cell_233, key_ok cell_333]

theorem band : bandB tab q = true := by decide +kernel
theorem tot : totB rows CF CO AreaDat.la60 = true := by decide +kernel

theorem cert : Cert tab hin rows q AreaDat.L60 CF CO AreaDat.la60 :=
  cert_of band g0 g1 g2 g3 (pair_of g0 pair0) (pair_of g1 pair1) (pair_of g2 pair2) (pair_of g3 pair3) keys
    (face_ok e22 c0 c0 c0 face0) (face_ok e22 c0 c0 c1 face1) (face_ok e22 c0 c1 c1 face2)
    (hS := AreaDat.hS) (hW := AreaDat.hW) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ AreaDat.area0 AreaDat.area1 AreaDat.area2 tot

/-- S17 -/
theorem s17 : S09 → S10 → S11 → S12 → S15 → S16 → S17 := s17_of cert

end P24.Count
