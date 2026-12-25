import P24.IndPack
import P24.IndPair
import P24.IndGraph
import P24.IndMins
import P24.IndFinStat

/-! # What a successful block says about one of its graphs -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk T24.Rows Hull24 CaseGeometry
open T24.Ind (NG NS sel adj common wide packA pack fin32 marks)

theorem L_or {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) (hg : ∀ k < n, g k < 2^w) : L w n f ||| L w n g = L w n fun k => f k ||| g k := by
  rw [L_pl, L_pl, L_pl]
  apply nat_ext; intro t
  rw [or_bit, testBit_pl (P24.Ang.fin_inj n) (fun a => hf a a.2), testBit_pl (P24.Ang.fin_inj n) (fun a => hg a a.2), testBit_pl (P24.Ang.fin_inj n) (fun a => Nat.or_lt_two_pow (hf a a.2) (hg a a.2))]
  constructor
  · rintro (⟨a, e, h⟩ | ⟨a, e, h⟩)
    · exact ⟨a, e, or_bit.mpr (Or.inl h)⟩
    · exact ⟨a, e, or_bit.mpr (Or.inr h)⟩
  · rintro ⟨a, e, h⟩
    exact (or_bit.mp h).imp (fun h => ⟨a, e, h⟩) (fun h => ⟨a, e, h⟩)
theorem or_le1 {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ||| b ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

/-- the test of a block for both formats: `B0`, `B1` digits of the numbers of common neighbours, `E` edges, `X` packed matrices -/
def Test (P : List Piece) (X : ℕ → ℕ) (B0 B1 E : ℕ) (skip : List ℕ) : Prop :=
  Nat.lor (fin32 (minsG P (sel (X 0)) (sel (X 1)) (sel (X 2)) (sel (X 3)) (sel (X 4)) (sel (X 5)) (Nat.sub NS (Nat.lor B0 B1)) B0 B1 E)
    (sel (X 0) + sel (X 1) + sel (X 2) + sel (X 3) + sel (X 4) + sel (X 5)) (X 0 + X 1 + X 2 + X 3 + X 4 + X 5)) (marks skip) = NG

/-- slots of the edges and of the digits -/
def xe (f : ℕ → ℕ) (s : ℕ) : ℕ := mk (s % 288) * ae f (576 * (s / 288) + ps (s % 288))
def ce (f : ℕ → ℕ) (s : ℕ) : ℕ := mk (s % 288) * TT f (24*((576 * (s / 288) + ps (s % 288))/576) + (576 * (s / 288) + ps (s % 288))%576/24) (24*((576 * (s / 288) + ps (s % 288))/576) + (576 * (s / 288) + ps (s % 288))%576%24)
def b0e (f : ℕ → ℕ) (s : ℕ) : ℕ := (ce f s >>> 15) &&& 1
def b1e (f : ℕ → ℕ) (s : ℕ) : ℕ := (ce f s >>> 16) &&& 1
theorem mk_le (s : ℕ) : mk (s % 288) ≤ 1 := (slot_facts _ (Nat.mod_lt _ (by norm_num))).2.2.1
theorem xe_le (f : ℕ → ℕ) (s : ℕ) : xe f s ≤ 1 := by have := Nat.mul_le_mul (mk_le s) (ae_le f (576 * (s / 288) + ps (s % 288))); exact this
theorem ce_lt (f : ℕ → ℕ) (s : ℕ) : ce f s < 2^72 :=
  (Nat.mul_le_mul (mk_le s) (TT_lt f _ _).le).trans_lt (by norm_num)
theorem xe_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) : sel (adj 32 (L 36 768 f)) = sl (xe f) := by
  rw [adj_eq hf, sel_eq fun k _ => (ae_le f k).trans_lt (by norm_num)]; rfl
theorem ce_eq {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) : common (L 36 768 f) = sl (ce f) := by
  rw [common_eq hf, sel_eq fun k _ => TT_lt f _ _]; rfl
theorem dig_eq (f : ℕ → ℕ) (c : ℕ) (hc : c ≤ 16) : (sl (ce f) >>> c) &&& NS = sl fun s => (ce f s >>> c) &&& 1 := by
  rw [NS_eq]
  exact L_shr_and c (by omega) (fun s _ => ce_lt f s) (fun _ _ => Nat.one_lt_two_pow (by omega))

attribute [local irreducible] T24.Ind.rep T24.Ind.NG T24.Ind.NS T24.Ind.fin32 T24.Ind.marks T24.Ind.common T24.Ind.adj T24.Ind.sel T24.Ind.pack minsG
theorem sixF (F : ℕ → ℕ) : ∑ l ∈ range 6, F l = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by simp only [sum_range_succ, sum_range_zero, zero_add]
theorem sY_eq (y : ℕ → ℕ → ℕ) : sl (y 0) + sl (y 1) + sl (y 2) + sl (y 3) + sl (y 4) + sl (y 5) = sl fun s => ∑ l ∈ range 6, y l s := by
  simp only [sl_add, sixF]
theorem sX_eq (w n N : ℕ) (z : ℕ → ℕ → ℕ) (u0 u1 u2 u3 u4 u5 : ℕ) :
    (L w n (z 0) + N * u0) + (L w n (z 1) + N * u1) + (L w n (z 2) + N * u2) + (L w n (z 3) + N * u3) + (L w n (z 4) + N * u4) + (L w n (z 5) + N * u5) =
      (L w n fun k => ∑ l ∈ range 6, z l k) + N * (u0 + u1 + u2 + u3 + u4 + u5) := by
  have : (L w n fun k => ∑ l ∈ range 6, z l k) = L w n (z 0) + L w n (z 1) + L w n (z 2) + L w n (z 3) + L w n (z 4) + L w n (z 5) := by simp only [L_add, sixF]
  rw [this]; ring

/-- **One graph of a block.** -/
theorem block (fin : FinCert) {P : List Piece} (T : Tab P) {V : ℕ → ℕ → List (Label → ℤ)} (hV : ∀ l < 6, ∀ D, Short (V l D))
    {G : ℕ → ℕ → ℕ} (hG : ∀ l < 6, ∀ D, G l D = L 36 576 (ent (V l D))) {f : ℕ → ℕ} (hf : ∀ r < 768, f r < 2^32) {Ds skip : List ℕ}
    (h : Test P (fun l => pack (G l) Ds) ((common (L 36 768 f) >>> 15) &&& NS) ((common (L 36 768 f) >>> 16) &&& NS) (sel (adj 32 (L 36 768 f))) skip)
    {g : ℕ} (hg : g < 32) (hs : g ∉ skip) (nd : skip.Nodup) :
    ∃ m : ℕ → ℕ, (∀ s < 9216, ∀ p ∈ P, inh (1 - (b0e f s ||| b1e f s)) (b0e f s) (b1e f s) (xe f s) p.g = 0 → ∀ h < 7,
        (m s : ℤ) - 2^56 - 6 * 2^52 - 2^50 * xe f s - 2^25 * ∑ l ∈ range 6, ((ye (V l) Ds s : ℤ) - 2^27) ≤
          ((nth 0 p.c h : ℕ) : ℤ) + xe f s * fr h p.a p.b + ∑ l ∈ range 6, ((ye (V l) Ds s : ℤ) - 2^27) * qr (l+1) h p.a p.b) ∧
      2^70 + 352019315328208447574 + 16777222 * ∑ i ∈ range 24, ∑ l ∈ range 6, pe (V l) Ds (576*g + 25*i) + 2^25 * ∑ t ∈ range 288, ∑ l ∈ range 6, ye (V l) Ds (288*g + t) ≤
        ∑ t ∈ range 288, mk t * m (288*g + t) + 288 * 2^60 + 1180915880006546096128 := by
  have b0l (s) : b0e f s ≤ 1 := Nat.and_le_right
  have b1l (s) : b1e f s ≤ 1 := Nat.and_le_right
  have e0 : (common (L 36 768 f) >>> 15) &&& NS = sl (b0e f) := by rw [ce_eq hf]; exact dig_eq f 15 (by norm_num)
  have e1 : (common (L 36 768 f) >>> 16) &&& NS = sl (b1e f) := by rw [ce_eq hf]; exact dig_eq f 16 (by norm_num)
  have ez : Nat.sub NS (Nat.lor (sl (b0e f)) (sl (b1e f))) = sl fun s => 1 - (b0e f s ||| b1e f s) := by
    have a : Nat.lor (sl (b0e f)) (sl (b1e f)) = sl fun s => b0e f s ||| b1e f s := L_or (fun s _ => (b0l s).trans_lt (by norm_num)) (fun s _ => (b1l s).trans_lt (by norm_num))
    rw [a, os, NS_eq]; exact sl_sub fun s _ => or_le1 (b0l s) (b1l s)
  have ey (l) (hl : l < 6) : sel (pack (G l) Ds) = sl (ye (V l) Ds) := sel_pack (hG l hl) (hV l hl) Ds
  have eX (l) (hl : l < 6) := pack_eq (hG l hl) Ds
  obtain ⟨u0, x0⟩ := eX 0 (by norm_num)
  obtain ⟨u1, x1⟩ := eX 1 (by norm_num)
  obtain ⟨u2, x2⟩ := eX 2 (by norm_num)
  obtain ⟨u3, x3⟩ := eX 3 (by norm_num)
  obtain ⟨u4, x4⟩ := eX 4 (by norm_num)
  obtain ⟨u5, x5⟩ := eX 5 (by norm_num)
  obtain ⟨m, hm, H⟩ := mins_eq T (y := fun l => ye (V l) Ds) (x := xe f) (z := fun s => 1 - (b0e f s ||| b1e f s)) (b0 := b0e f) (b1 := b1e f)
    (fun l hl s _ => ye_lt (hV l hl) Ds s) (fun s _ => xe_le f s) (fun s _ => Nat.sub_le _ _) (fun s _ => b0l s) (fun s _ => b1l s)
  refine ⟨m, fun s hs => (H s hs).2, ?_⟩
  have sY := sY_eq fun l => ye (V l) Ds
  have sX := sX_eq 36 18432 (2^(36*18432)) (fun l => pe (V l) Ds) u0 u1 u2 u3 u4 u5
  unfold Test at h
  beta_reduce at h
  rw [e0, e1, ez, xe_eq hf, ey 0 (by norm_num), ey 1 (by norm_num), ey 2 (by norm_num), ey 3 (by norm_num), ey 4 (by norm_num), ey 5 (by norm_num)] at h
  beta_reduce at sY sX hm
  rw [hm, sY, x0, x1, x2, x3, x4, x5, sX] at h
  have q1 (s : ℕ) (_ : s < 9216) : ∑ l ∈ range 6, ye (V l) Ds s < 6 * 2^28 := by
    rw [sixF]
    have a (l) (hl : l < 6) := ye_lt (hV l hl) Ds s
    have := a 0 (by norm_num); have := a 1 (by norm_num); have := a 2 (by norm_num); have := a 3 (by norm_num); have := a 4 (by norm_num); have := a 5 (by norm_num)
    omega
  have q2 (k : ℕ) (_ : k < 18432) : ∑ l ∈ range 6, pe (V l) Ds k ≤ 6 * 352321536 := by
    rw [sixF]
    have a (l) (hl : l < 6) := pe_le (hV l hl) Ds k
    have := a 0 (by norm_num); have := a 1 (by norm_num); have := a 2 (by norm_num); have := a 3 (by norm_num); have := a 4 (by norm_num); have := a 5 (by norm_num)
    omega
  have r := fin m (fun s => ∑ l ∈ range 6, ye (V l) Ds s) (fun k => ∑ l ∈ range 6, pe (V l) Ds k) (u0 + u1 + u2 + u3 + u4 + u5) skip g (fun s hs => (H s hs).1) q1 q2 hg hs nd h
  exact r
end P24.Ind
