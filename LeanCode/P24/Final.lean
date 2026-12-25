import P24.Main
import P24.RefMain
import P24.ClassCom
import P24.WalkMain
import P24.ClsMain
import P24.PlanFaces
import P24.PlanAdm
import P24.PlanDegMain
import P24.PlanTwinMain
import P24.PriceS25
import P24.SepNear
import P24.SepCap
import P24.CrossMain
import P24.CrossEdge
import P24.PairMain
import P24.ShareMain
import P24.SharePair
import P24.ShareVert
import P24.FaceBulk
import P24.IndMain
import P24.IndDataMain
import P24.IndFin
import P24.IndReal
import P24.AngGramFin
import P24.AngLeaf
import P24.AngLabel
import P24.GoodFin
import P24.AngPairMain
import P24.CountMain
import P24.TermEnd

/-! # All parts together -/
namespace P24
open T24.Price in
/-- **The theorem for 24 points**, in the form of `P24.Statement`. -/
theorem closing : Statement := by
  have h09 := Sep.s09
  have h10 := Sep.s10 h09
  have h11 := Plan.s11 h09 h10
  have h16 := Plan.s16 h09 h10
  have h12 := Plan.s12 h10 h16
  have h14 := Cross.s14 h09
  have h15 := Cross.s15 h09 h10 h14
  have h17 := Count.s17 h09 h10 h11 h12 h15 h16
  have h20 := Plan.s20 h09 h10 h15 h16 h17
  have h21 := Plan.s21 h09 h10 h15 h16 h17
  have h22 := Plan.s22 h09 h10 h11 h12 h15 h16 h17 h20 h21
  have h23 := Class.s23
  have h24 := Pair.s24 h09 h10 h11 h12 h15 h16 h17 h21 h22
  have h25 := Price.s25 h09 h11 h12 h16 h17 h22
  have h26 := Price.s26_of PriceCalc.faceP Price.pairP Price.vertP h09 h11 h12 h16 h17 h22 h24
  have h35 := Ind.s35_of Ind.dataCert Ind.finCert (Ind.realCert h09 h11 h22 h23 h24 h25) h22
  have h36 := s36 h22 h26 Walk.s31 Class.s34 h35
  have h42 := Ang.s42 (Ang.tree (Ang.leaf_sound (Ang.pair_sound h16 h22 h23 h24) Ang.gram_sound h10 h12 h16 h17) h16 h17) h09 h11 h12 h16 h17
  exact main Ref.s02 Ref.s08 h09 h10 h36 h42 (Term.s50 h09 h10 h11 h12 h14 h15 h16 h17 h21 h24)
end P24
