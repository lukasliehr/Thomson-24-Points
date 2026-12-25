import P24.PricePair0
import P24.PricePair1
import P24.PricePair2
import T24.Price.Link
set_option Elab.async false
set_option maxRecDepth 100000
/-! # The stored pair checks together with a bound for the ends of the intervals -/
namespace P24.PC
noncomputable section
open T24.Price
def bdl (l : List Nat) : Bool := l.all fun b => Nat.ble b 4294967296
def bdB (l : List Nb) : Bool := l.all fun g => bdl g.l0 && (bdl g.l1 && (bdl g.l2 && bdl g.l3))
def PairB (T : T24.Price.Tb) (k : Nat) : Prop := ∃ g : Nb, pairOK T (nthL n0 T.non k) g.l0 g.l1 g.l2 g.l3 = true ∧ bdl g.l0 = true ∧ bdl g.l1 = true ∧ bdl g.l2 = true ∧ bdl g.l3 = true
theorem segB {T : T24.Price.Tb} : ∀ {l : List Nb} {k b : Nat}, P24.PC.pairsOK T l k = true → bdB l = true → k + l.length = b → Seg k b (PairB T)
  | [], k, b, _, _, e => fun j l u => absurd u (Nat.not_lt.mpr (e ▸ l))
  | g :: l, k, b, h, c, e => by
    have h := bt_and h
    simp only [bdB, List.all_cons, Bool.and_eq_true] at c
    exact (Seg.one (P := PairB T) ⟨g, h.1, c.1⟩).trans (segB (l := l) h.2 c.2 (by rw [← e, List.length_cons]; omega))
theorem pb0 : Seg 0 10 (PairB tb0) := (segB (b := 10) np0_0 (by decide +kernel) rfl)
theorem pb1 : Seg 0 10 (PairB tb1) := (segB (b := 10) np1_0 (by decide +kernel) rfl)
theorem pb2 : Seg 0 28 (PairB tb2) := (segB (b := 10) np2_0 (by decide +kernel) rfl).trans ((segB (b := 20) np2_1 (by decide +kernel) rfl).trans ((segB (b := 28) np2_2 (by decide +kernel) rfl)))
theorem pb3 : Seg 0 10 (PairB tb3) := (segB (b := 10) np3_0 (by decide +kernel) rfl)
theorem pb4 : Seg 0 6 (PairB tb4) := (segB (b := 6) np4_0 (by decide +kernel) rfl)
theorem pb5 : Seg 0 15 (PairB tb5) := (segB (b := 10) np5_0 (by decide +kernel) rfl).trans ((segB (b := 15) np5_1 (by decide +kernel) rfl))
theorem pb6 : Seg 0 10 (PairB tb6) := (segB (b := 10) np6_0 (by decide +kernel) rfl)
theorem pb7 : Seg 0 6 (PairB tb7) := (segB (b := 6) np7_0 (by decide +kernel) rfl)
theorem pb8 : Seg 0 6 (PairB tb8) := (segB (b := 6) np8_0 (by decide +kernel) rfl)
theorem pb9 : Seg 0 15 (PairB tb9) := (segB (b := 10) np9_0 (by decide +kernel) rfl).trans ((segB (b := 15) np9_1 (by decide +kernel) rfl))
theorem pb10 : Seg 0 15 (PairB tb10) := (segB (b := 10) np10_0 (by decide +kernel) rfl).trans ((segB (b := 15) np10_1 (by decide +kernel) rfl))
theorem pb11 : Seg 0 10 (PairB tb11) := (segB (b := 10) np11_0 (by decide +kernel) rfl)
theorem pb12 : Seg 0 15 (PairB tb12) := (segB (b := 10) np12_0 (by decide +kernel) rfl).trans ((segB (b := 15) np12_1 (by decide +kernel) rfl))
theorem pb13 : Seg 0 10 (PairB tb13) := (segB (b := 10) np13_0 (by decide +kernel) rfl)
theorem pb14 : Seg 0 10 (PairB tb14) := (segB (b := 10) np14_0 (by decide +kernel) rfl)
theorem pb15 : Seg 0 15 (PairB tb15) := (segB (b := 10) np15_0 (by decide +kernel) rfl).trans ((segB (b := 15) np15_1 (by decide +kernel) rfl))
theorem pb16 : Seg 0 10 (PairB tb16) := (segB (b := 10) np16_0 (by decide +kernel) rfl)
theorem pb17 : Seg 0 15 (PairB tb17) := (segB (b := 10) np17_0 (by decide +kernel) rfl).trans ((segB (b := 15) np17_1 (by decide +kernel) rfl))
theorem pb18 : Seg 0 15 (PairB tb18) := (segB (b := 10) np18_0 (by decide +kernel) rfl).trans ((segB (b := 15) np18_1 (by decide +kernel) rfl))
theorem pb19 : Seg 0 10 (PairB tb19) := (segB (b := 10) np19_0 (by decide +kernel) rfl)
theorem pb20 : Seg 0 10 (PairB tb20) := (segB (b := 10) np20_0 (by decide +kernel) rfl)
theorem pb21 : Seg 0 15 (PairB tb21) := (segB (b := 10) np21_0 (by decide +kernel) rfl).trans ((segB (b := 15) np21_1 (by decide +kernel) rfl))
theorem pb22 : Seg 0 15 (PairB tb22) := (segB (b := 10) np22_0 (by decide +kernel) rfl).trans ((segB (b := 15) np22_1 (by decide +kernel) rfl))
theorem pb23 : Seg 0 10 (PairB tb23) := (segB (b := 10) np23_0 (by decide +kernel) rfl)
theorem pb24 : Seg 0 15 (PairB tb24) := (segB (b := 10) np24_0 (by decide +kernel) rfl).trans ((segB (b := 15) np24_1 (by decide +kernel) rfl))
theorem pb25 : Seg 0 10 (PairB tb25) := (segB (b := 10) np25_0 (by decide +kernel) rfl)
theorem pb26 : Seg 0 10 (PairB tb26) := (segB (b := 10) np26_0 (by decide +kernel) rfl)
theorem pb27 : Seg 0 15 (PairB tb27) := (segB (b := 10) np27_0 (by decide +kernel) rfl).trans ((segB (b := 15) np27_1 (by decide +kernel) rfl))
theorem pb28 : Seg 0 15 (PairB tb28) := (segB (b := 10) np28_0 (by decide +kernel) rfl).trans ((segB (b := 15) np28_1 (by decide +kernel) rfl))
theorem pb29 : Seg 0 10 (PairB tb29) := (segB (b := 10) np29_0 (by decide +kernel) rfl)
theorem pb30 : Seg 0 10 (PairB tb30) := (segB (b := 10) np30_0 (by decide +kernel) rfl)
theorem pb31 : Seg 0 10 (PairB tb31) := (segB (b := 10) np31_0 (by decide +kernel) rfl)
theorem pb32 : Seg 0 10 (PairB tb32) := (segB (b := 10) np32_0 (by decide +kernel) rfl)
theorem pairB_all : ∀ T ∈ tbs, Seg 0 T.non.length (PairB T) := by
  intro T hT
  simp only [tbs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pb0
  · exact pb1
  · exact pb2
  · exact pb3
  · exact pb4
  · exact pb5
  · exact pb6
  · exact pb7
  · exact pb8
  · exact pb9
  · exact pb10
  · exact pb11
  · exact pb12
  · exact pb13
  · exact pb14
  · exact pb15
  · exact pb16
  · exact pb17
  · exact pb18
  · exact pb19
  · exact pb20
  · exact pb21
  · exact pb22
  · exact pb23
  · exact pb24
  · exact pb25
  · exact pb26
  · exact pb27
  · exact pb28
  · exact pb29
  · exact pb30
  · exact pb31
  · exact pb32
/-- labels and prices of the pairs are small -/
theorem ne_ok : (tbs.all fun T => T.non.all fun e => Nat.blt e.a T.n && (Nat.blt e.b T.n && (Nat.blt e.p0 (2^64) && (Nat.blt e.p1 (2^64) && (Nat.blt e.p2 (2^64) && Nat.blt e.p3 (2^64)))))) = true := by decide +kernel
end
end P24.PC
