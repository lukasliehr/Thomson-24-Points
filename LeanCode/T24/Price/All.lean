import T24.Price.P0
import T24.Price.P1
import T24.Price.P2
import T24.Price.P3
import T24.Price.P4
import T24.Price.P5
import T24.Price.P6
import T24.Price.P7
import T24.Price.P8
import T24.Price.P9
import T24.Price.Link
set_option Elab.async false
/-!
# The price tables

`price_tables` covers the 91 tables of integers behind the traversal (tables A, B, C of `T24.Core`) and the class bounds (88 certificates in
`T24.Data.Classes`).  They come from 33 different price tables `tb0, ..., tb32`.  The meaning of the checks is described in `T24/Price.lean`
(prices) and `T24/Price/Link.lean` (integers).
-/
namespace T24.Price
/-- All checks of the price table `T` succeed: no pair, face or label is missing; the prices of nonadjacent pairs and vertices; the prices of faces. -/
def Valid (T : Tb) : Prop := compl T = 1 ∧ pairsOK T = 1 ∧ facesOK T = 1
/-- The integers `ln` with the threshold `th` follow from the prices of `T`, see `lk`. -/
def Follows (ln : Nat → Nat → Nat → Nat) (th : Nat) (T : Tb) (sk : Nat) (ps : List Nat) : Prop := ∃ p0 f0, lk T sk ln ps th p0 f0 ≠ 0
theorem valid_0 : Valid tb0 := ⟨compl_0, pairs_0, faces_0⟩
theorem valid_1 : Valid tb1 := ⟨compl_1, pairs_1, faces_1⟩
theorem valid_2 : Valid tb2 := ⟨compl_2, pairs_2, faces_2⟩
theorem valid_3 : Valid tb3 := ⟨compl_3, pairs_3, faces_3⟩
theorem valid_4 : Valid tb4 := ⟨compl_4, pairs_4, faces_4⟩
theorem valid_5 : Valid tb5 := ⟨compl_5, pairs_5, faces_5⟩
theorem valid_6 : Valid tb6 := ⟨compl_6, pairs_6, faces_6⟩
theorem valid_7 : Valid tb7 := ⟨compl_7, pairs_7, faces_7⟩
theorem valid_8 : Valid tb8 := ⟨compl_8, pairs_8, faces_8⟩
theorem valid_9 : Valid tb9 := ⟨compl_9, pairs_9, faces_9⟩
theorem valid_10 : Valid tb10 := ⟨compl_10, pairs_10, faces_10⟩
theorem valid_11 : Valid tb11 := ⟨compl_11, pairs_11, faces_11⟩
theorem valid_12 : Valid tb12 := ⟨compl_12, pairs_12, faces_12⟩
theorem valid_13 : Valid tb13 := ⟨compl_13, pairs_13, faces_13⟩
theorem valid_14 : Valid tb14 := ⟨compl_14, pairs_14, faces_14⟩
theorem valid_15 : Valid tb15 := ⟨compl_15, pairs_15, faces_15⟩
theorem valid_16 : Valid tb16 := ⟨compl_16, pairs_16, faces_16⟩
theorem valid_17 : Valid tb17 := ⟨compl_17, pairs_17, faces_17⟩
theorem valid_18 : Valid tb18 := ⟨compl_18, pairs_18, faces_18⟩
theorem valid_19 : Valid tb19 := ⟨compl_19, pairs_19, faces_19⟩
theorem valid_20 : Valid tb20 := ⟨compl_20, pairs_20, faces_20⟩
theorem valid_21 : Valid tb21 := ⟨compl_21, pairs_21, faces_21⟩
theorem valid_22 : Valid tb22 := ⟨compl_22, pairs_22, faces_22⟩
theorem valid_23 : Valid tb23 := ⟨compl_23, pairs_23, faces_23⟩
theorem valid_24 : Valid tb24 := ⟨compl_24, pairs_24, faces_24⟩
theorem valid_25 : Valid tb25 := ⟨compl_25, pairs_25, faces_25⟩
theorem valid_26 : Valid tb26 := ⟨compl_26, pairs_26, faces_26⟩
theorem valid_27 : Valid tb27 := ⟨compl_27, pairs_27, faces_27⟩
theorem valid_28 : Valid tb28 := ⟨compl_28, pairs_28, faces_28⟩
theorem valid_29 : Valid tb29 := ⟨compl_29, pairs_29, faces_29⟩
theorem valid_30 : Valid tb30 := ⟨compl_30, pairs_30, faces_30⟩
theorem valid_31 : Valid tb31 := ⟨compl_31, pairs_31, faces_31⟩
theorem valid_32 : Valid tb32 := ⟨compl_32, pairs_32, faces_32⟩
theorem valid_at : ∀ i, i < 33 → Valid (tbAt i)
  | 0, _ => valid_0
  | 1, _ => valid_1
  | 2, _ => valid_2
  | 3, _ => valid_3
  | 4, _ => valid_4
  | 5, _ => valid_5
  | 6, _ => valid_6
  | 7, _ => valid_7
  | 8, _ => valid_8
  | 9, _ => valid_9
  | 10, _ => valid_10
  | 11, _ => valid_11
  | 12, _ => valid_12
  | 13, _ => valid_13
  | 14, _ => valid_14
  | 15, _ => valid_15
  | 16, _ => valid_16
  | 17, _ => valid_17
  | 18, _ => valid_18
  | 19, _ => valid_19
  | 20, _ => valid_20
  | 21, _ => valid_21
  | 22, _ => valid_22
  | 23, _ => valid_23
  | 24, _ => valid_24
  | 25, _ => valid_25
  | 26, _ => valid_26
  | 27, _ => valid_27
  | 28, _ => valid_28
  | 29, _ => valid_29
  | 30, _ => valid_30
  | 31, _ => valid_31
  | 32, _ => valid_32
  | n + 33, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 33 n))
/-- Tables A and B have the degrees 4, 5, 6, 7 as labels, table C has seven labels of degrees 4, 5, 6, 7, 5, 5, 6.  They and all class certificates follow from
price tables that pass all checks. -/
theorem price_tables :
    (Valid tb0 ∧ tb0.n = 4 ∧ tb0.deg = 0x7654 ∧ Follows (lnG [tabA0, tabA1, tabA2, tabA3] 4) thA tb0 0 [0, 1, 2, 3]) ∧
    (Valid tb1 ∧ tb1.n = 4 ∧ tb1.deg = 0x7654 ∧ Follows (lnG [tabB0, tabB1, tabB2, tabB3] 4) thB tb1 0 [0, 1, 2, 3]) ∧
    (Valid tb2 ∧ tb2.n = 7 ∧ tb2.deg = 0x6557654 ∧ Follows (lnG [tabC0, tabC1, tabC2, tabC3, tabC4, tabC5, tabC6] 7) thC tb2 0 [0, 1, 2, 3, 4, 5, 6]) ∧
    (∀ c ∈ classes, ∃ T sk ps, Valid T ∧ lbOK c T sk ps ≠ 0 ∧ Follows (lnC c) c.th T sk ps) := by
  have one : (1 : Nat) ≠ 0 := by decide
  refine ⟨⟨valid_0, rfl, rfl, _, _, linkA ▸ one⟩, ⟨valid_1, rfl, rfl, _, _, linkB ▸ one⟩, ⟨valid_2, rfl, rfl, _, _, linkC ▸ one⟩, fun c hc => ?_⟩
  obtain ⟨k, hk, h⟩ := lks_spec classes links linkClasses c hc
  have h := an_ne h
  exact ⟨tbAt k.i, k.sk, k.ps, valid_at k.i (links_lt k hk), h.1, k.p0, k.f0, h.2⟩
end T24.Price
/-- info: 'T24.Price.price_tables' depends on axioms: [propext] -/
#guard_msgs in #print axioms T24.Price.price_tables
