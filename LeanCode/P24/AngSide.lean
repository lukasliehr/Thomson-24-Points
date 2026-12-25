import P24.AngLane

/-! # One side of a face: the packed values at the 26 nodes

`Y n = 2^59 + U0 n + Σ (2^34 - x_l) UL_l n ± Σ (z_l - 2^16) TQ_l n - max (c n) (c (n-1)) + (32 outside the range)`. -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open T24.One (at' U0 D0 DN DE UL DL TQ sumI)
open Finset

/-- entry `n` of the table row `l` -/
def tb (L : List (List ℤ)) (l n : ℕ) : ℤ := at' (L.getD l []) n
theorem sumI_eq : ∀ (L : List (List ℤ)) (n : ℕ), L.length = 6 → sumI L n = tb L 0 n + tb L 1 n + tb L 2 n + tb L 3 n + tb L 4 n + tb L 5 n
  | [a, b, c, d, e, f], n, _ => by simp [sumI, tb]

/-- a packed constant and its lanes -/
def Is (c : ℕ) (f : ℕ → ℤ) : Prop := (∀ n < 26, 0 ≤ f n) ∧ c = pn 26 fun n => (f n).toNat
theorem Is.of {c : ℕ} {f : ℕ → ℤ} (h : T24.One.eqL c f = true) : Is c f := ⟨fun n hn => ((eqL_spec h).1 n hn).1, (eqL_spec h).2⟩

structure Kon : Prop where
  KP : Is T24.Ang.KP fun n => 2^59 + at' U0 n + 2^34 * sumI UL n - 2^16 * sumI TQ n
  KM : Is T24.Ang.KM fun n => 2^59 + at' U0 n + 2^34 * sumI UL n + 2^16 * sumI TQ n
  KD : Is T24.Ang.KD fun n => 2^62 + at' D0 n + 2^34 * sumI DL n
  QN : Is T24.Ang.QN fun n => 2^33 - at' DN n
  QE : Is T24.Ang.QE fun n => at' DE n
  PP : ∀ l < 6, Is ([T24.Ang.PP1, T24.Ang.PP2, T24.Ang.PP3, T24.Ang.PP4, T24.Ang.PP5, T24.Ang.PP6].getD l 0) fun n => 2^21 - tb UL l n
  QD : ∀ l < 6, Is ([T24.Ang.QD1, T24.Ang.QD2, T24.Ang.QD3, T24.Ang.QD4, T24.Ang.QD5, T24.Ang.QD6].getD l 0) fun n => 2^22 - tb DL l n
  TP : ∀ l < 6, Is ([T24.Ang.TP1, T24.Ang.TP2, T24.Ang.TP3, T24.Ang.TP4, T24.Ang.TP5, T24.Ang.TP6].getD l 0) fun n => 2^39 + tb TQ l n
  TM : ∀ l < 6, Is ([T24.Ang.TM1, T24.Ang.TM2, T24.Ang.TM3, T24.Ang.TM4, T24.Ang.TM5, T24.Ang.TM6].getD l 0) fun n => 2^39 - tb TQ l n
  eq : ∀ l < 6, tb TQ l 7 = tb TQ l 8

theorem kon : Kon := by
  have h := T24.One.lanes
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  have g (l : ℕ) (hl : l < 6) := rg_iff.mp h6 l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  exact ⟨.of h1, .of h2, .of h3, .of h4, .of h5, fun l hl => .of (g l hl).1.1.1.1, fun l hl => .of (g l hl).1.1.1.2,
    fun l hl => .of (g l hl).1.1.2, fun l hl => .of (g l hl).1.2, fun l hl => (g l hl).2⟩

/-- `Σ (2^34 - x_l) L_l n` -/
def ls (L : List (List ℤ)) (x : ℕ → ℕ) (n : ℕ) : ℤ :=
  (2^34 - (x 0 : ℤ)) * tb L 0 n + (2^34 - (x 1 : ℤ)) * tb L 1 n + (2^34 - (x 2 : ℤ)) * tb L 2 n + (2^34 - (x 3 : ℤ)) * tb L 3 n
    + (2^34 - (x 4 : ℤ)) * tb L 4 n + (2^34 - (x 5 : ℤ)) * tb L 5 n
/-- `Σ (z_l - 2^16) TQ_l n` -/
def lz (z : ℕ → ℕ) (n : ℕ) : ℤ :=
  ((z 0 : ℤ) - 2^16) * tb TQ 0 n + ((z 1 : ℤ) - 2^16) * tb TQ 1 n + ((z 2 : ℤ) - 2^16) * tb TQ 2 n + ((z 3 : ℤ) - 2^16) * tb TQ 3 n
    + ((z 4 : ℤ) - 2^16) * tb TQ 4 n + ((z 5 : ℤ) - 2^16) * tb TQ 5 n
def sx6 (x : ℕ → ℕ) : ℕ := x 0 + x 1 + x 2 + x 3 + x 4 + x 5
/-- curvature of a side on the interval from node `n` to node `n+1`, unit `2^-61` -/
def dd (x : ℕ → ℕ) (lb m n : ℕ) : ℤ := at' D0 n + ls DL x n - lb * at' DN n + m * at' DE n
/-- its positive part, unit `2^-55` -/
def cc (x : ℕ → ℕ) (lb m n : ℕ) : ℕ := (dd x lb m n / 64).toNat

/-- largest value of `(2^34 - x) u` for `0 ≤ x ≤ 2^36` -/
def mu (u : ℤ) : ℤ := if 0 ≤ u then 2^34 * u else -(3 * 2^34 * u)
theorem mu_le {x : ℕ} (h : x < 2^36) (u : ℤ) : (2^34 - (x : ℤ)) * u ≤ mu u ∧ -mu (-u) ≤ (2^34 - (x : ℤ)) * u := by
  have h' : (x : ℤ) < 2^36 := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  unfold mu
  constructor
  · split_ifs with c <;> nlinarith
  · split_ifs with c <;> nlinarith
theorem z_le {z : ℕ} (h : z < 2^17) (u : ℤ) : ((z : ℤ) - 2^16) * u ≤ 2^16 * |u| ∧ -(2^16 * |u|) ≤ ((z : ℤ) - 2^16) * u := by
  have h' : (z : ℤ) < 2^17 := by exact_mod_cast h
  have a : |((z : ℤ) - 2^16) * u| ≤ 2^16 * |u| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg u)
  exact ⟨(abs_le.mp a).2, (abs_le.mp a).1⟩
def sm (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
theorem bnd : ∀ n < 26, 2^57 + 2^50 ≤ 2^59 + at' U0 n - sm (fun l => mu (-tb UL l n)) - 2^16 * sm (fun l => |tb TQ l n|) ∧
    2^59 + at' U0 n + sm (fun l => mu (tb UL l n)) + 2^16 * sm (fun l => |tb TQ l n|) < 2^61 ∧
    at' D0 n + sm (fun l => mu (tb DL l n)) + 2^18 * at' DE n < 2^56 ∧ -2^56 < at' D0 n - sm (fun l => mu (-tb DL l n)) - 2^18 * at' DN n ∧
    0 ≤ at' DN n ∧ 0 ≤ at' DE n := by decide +kernel
theorem last0 : at' D0 25 = -1 ∧ at' DN 25 = 0 ∧ at' DE 25 = 0 ∧ ∀ l < 6, tb DL l 25 = 0 := by decide +kernel

theorem ls_le {x : ℕ → ℕ} (hx : ∀ l, x l < 2^36) (L : List (List ℤ)) (n : ℕ) :
    ls L x n ≤ sm (fun l => mu (tb L l n)) ∧ -sm (fun l => mu (-tb L l n)) ≤ ls L x n := by
  have a (l) := mu_le (hx l) (tb L l n)
  unfold ls sm
  exact ⟨by linarith [(a 0).1, (a 1).1, (a 2).1, (a 3).1, (a 4).1, (a 5).1], by linarith [(a 0).2, (a 1).2, (a 2).2, (a 3).2, (a 4).2, (a 5).2]⟩
theorem lz_le {z : ℕ → ℕ} (hz : ∀ l, z l < 2^17) (n : ℕ) : |lz z n| ≤ 2^16 * sm (fun l => |tb TQ l n|) := by
  have a (l) := z_le (hz l) (tb TQ l n)
  unfold lz sm
  exact abs_le.mpr ⟨by linarith [(a 0).2, (a 1).2, (a 2).2, (a 3).2, (a 4).2, (a 5).2], by linarith [(a 0).1, (a 1).1, (a 2).1, (a 3).1, (a 4).1, (a 5).1]⟩
theorem dd_le {x : ℕ → ℕ} (hx : ∀ l, x l < 2^36) {lb m n : ℕ} (hl : lb < 2^18) (hm : m < 2^18) (hn : n < 26) : |dd x lb m n| < 2^56 := by
  obtain ⟨-, -, a, b, c, d⟩ := bnd n hn
  have e := ls_le hx DL n
  have l1 : (lb : ℤ) * at' DN n ≤ 2^18 * at' DN n := mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) c
  have m1 : (m : ℤ) * at' DE n ≤ 2^18 * at' DE n := mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) d
  have l0 : 0 ≤ (lb : ℤ) * at' DN n := mul_nonneg (Int.natCast_nonneg _) c
  have m0 : 0 ≤ (m : ℤ) * at' DE n := mul_nonneg (Int.natCast_nonneg _) d
  unfold dd
  exact abs_lt.mpr ⟨by linarith [e.2], by linarith [e.1]⟩
theorem cc_last (x : ℕ → ℕ) (lb m : ℕ) : cc x lb m 25 = 0 := by
  obtain ⟨a, b, c, d⟩ := last0
  have : dd x lb m 25 = -1 := by
    unfold dd ls
    rw [a, b, c, d 0 (by decide), d 1 (by decide), d 2 (by decide), d 3 (by decide), d 4 (by decide), d 5 (by decide)]; ring
  rw [cc, this]; rfl
theorem cc_lt {x : ℕ → ℕ} (hx : ∀ l, x l < 2^36) {lb m n : ℕ} (hl : lb < 2^18) (hm : m < 2^18) (hn : n < 26) : cc x lb m n < 2^50 := by
  have := abs_lt.mp (dd_le hx hl hm hn)
  unfold cc; omega

theorem Is.at {c : ℕ} {f : ℕ → ℤ} (h : Is c f) (n : Fin 26) : (((f n).toNat : ℕ) : ℤ) = f n := Int.toNat_of_nonneg (h.1 n n.2)

/-- value of a side before the curvature is taken off, without the shifts of the fields -/
def vv (sg : ℕ) (x z : ℕ → ℕ) (n : ℕ) : ℤ := 2^59 + at' U0 n + ls UL x n + (if sg = 0 then lz z n else -lz z n)

theorem valP_eq (x z : ℕ → ℕ) : ∃ f : Fin 26 → ℕ, T24.Ang.valP (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = pn 26 f ∧
    ∀ n, (f n : ℤ) = 2^59 + at' U0 n + ls UL x n + lz z n + 2^21 * sx6 x + 2^39 * sx6 z := by
  have K := kon
  have p0 := K.PP 0 (by decide); have p1 := K.PP 1 (by decide); have p2 := K.PP 2 (by decide)
  have p3 := K.PP 3 (by decide); have p4 := K.PP 4 (by decide); have p5 := K.PP 5 (by decide)
  have t0 := K.TP 0 (by decide); have t1 := K.TP 1 (by decide); have t2 := K.TP 2 (by decide)
  have t3 := K.TP 3 (by decide); have t4 := K.TP 4 (by decide); have t5 := K.TP 5 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at p0 p1 p2 p3 p4 p5 t0 t1 t2 t3 t4 t5
  unfold T24.Ang.valP
  simp only [oa, om]
  rw [K.KP.2, p0.2, p1.2, p2.2, p3.2, p4.2, p5.2, t0.2, t1.2, t2.2, t3.2, t4.2, t5.2]
  simp only [mul_pn, pn_add]
  refine ⟨_, rfl, fun n => ?_⟩
  push_cast only [Nat.cast_add, Nat.cast_mul]
  rw [K.KP.at n, p0.at n, p1.at n, p2.at n, p3.at n, p4.at n, p5.at n, t0.at n, t1.at n, t2.at n, t3.at n, t4.at n, t5.at n, sumI_eq UL n rfl, sumI_eq TQ n rfl]
  unfold ls lz sx6; push_cast; ring

theorem valM_eq (x z : ℕ → ℕ) : ∃ f : Fin 26 → ℕ, T24.Ang.valM (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) = pn 26 f ∧
    ∀ n, (f n : ℤ) = 2^59 + at' U0 n + ls UL x n - lz z n + 2^21 * sx6 x + 2^39 * sx6 z := by
  have K := kon
  have p0 := K.PP 0 (by decide); have p1 := K.PP 1 (by decide); have p2 := K.PP 2 (by decide)
  have p3 := K.PP 3 (by decide); have p4 := K.PP 4 (by decide); have p5 := K.PP 5 (by decide)
  have t0 := K.TM 0 (by decide); have t1 := K.TM 1 (by decide); have t2 := K.TM 2 (by decide)
  have t3 := K.TM 3 (by decide); have t4 := K.TM 4 (by decide); have t5 := K.TM 5 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at p0 p1 p2 p3 p4 p5 t0 t1 t2 t3 t4 t5
  unfold T24.Ang.valM
  simp only [oa, om]
  rw [K.KM.2, p0.2, p1.2, p2.2, p3.2, p4.2, p5.2, t0.2, t1.2, t2.2, t3.2, t4.2, t5.2]
  simp only [mul_pn, pn_add]
  refine ⟨_, rfl, fun n => ?_⟩
  push_cast only [Nat.cast_add, Nat.cast_mul]
  rw [K.KM.at n, p0.at n, p1.at n, p2.at n, p3.at n, p4.at n, p5.at n, t0.at n, t1.at n, t2.at n, t3.at n, t4.at n, t5.at n, sumI_eq UL n rfl, sumI_eq TQ n rfl]
  unfold ls lz sx6; push_cast; ring

theorem curv_eq {x : ℕ → ℕ} (hx : ∀ l, x l < 2^36) {lb m : ℕ} (hl : lb < 2^18) (hm : m < 2^18) :
    T24.Ang.curv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (sx6 x) lb m = pn 26 fun n => max (cc x lb m n) (up (fun k : Fin 26 => cc x lb m k) n) := by
  have K := kon
  have p0 := K.QD 0 (by decide); have p1 := K.QD 1 (by decide); have p2 := K.QD 2 (by decide)
  have p3 := K.QD 3 (by decide); have p4 := K.QD 4 (by decide); have p5 := K.QD 5 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at p0 p1 p2 p3 p4 p5
  have e : ∃ f : Fin 26 → ℕ, T24.Ang.KD + x 0 * T24.Ang.QD1 + x 1 * T24.Ang.QD2 + x 2 * T24.Ang.QD3 + x 3 * T24.Ang.QD4 + x 4 * T24.Ang.QD5 + x 5 * T24.Ang.QD6
      + lb * T24.Ang.QN + m * T24.Ang.QE = pn 26 f ∧ ∀ n, (f n : ℤ) = 2^62 + dd x lb m n + 2^22 * sx6 x + 2^33 * lb := by
    rw [K.KD.2, p0.2, p1.2, p2.2, p3.2, p4.2, p5.2, K.QN.2, K.QE.2]
    simp only [mul_pn, pn_add]
    refine ⟨_, rfl, fun n => ?_⟩
    push_cast only [Nat.cast_add, Nat.cast_mul]
    rw [K.KD.at n, p0.at n, p1.at n, p2.at n, p3.at n, p4.at n, p5.at n, K.QN.at n, K.QE.at n, sumI_eq DL n rfl]
    unfold dd ls sx6; push_cast; ring
  obtain ⟨f, ef, hf⟩ := e
  have b (n : Fin 26) := abs_lt.mp (dd_le hx hl hm n.2)
  have g (n : Fin 26) : ((sx6 x <<< 22) + (lb <<< 33)) * 1 ≤ f n := by
    have := hf n; have := b n
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  have q (n : Fin 26) : f n - ((sx6 x <<< 22) + (lb <<< 33)) * 1 = (2^62 + dd x lb m n).toNat := by
    have := hf n; have := b n; have := g n
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at *; omega
  have c (n : Fin 26) : ((2^62 + dd x lb m n).toNat - 2^62) / 64 = cc x lb m n := by
    have := b n; unfold cc; omega
  unfold T24.Ang.curv
  simp only [oa, om, os, ol]
  rw [ef, R26_eq, mul_pn, pn_sub _ g, pn_congr _ q, pos_eq (fun n => by have := b n; omega), pn_congr _ c]
  unfold T24.Ang.mx1
  rw [ol, pn_up (fun n : Fin 26 => cc x lb m n) (cc_last x lb m), mx2_eq]
  · intro n; exact (cc_lt hx hl hm n.2).trans (by decide)
  · intro n; unfold up
    split_ifs
    · decide
    · exact (cc_lt hx hl hm (by omega)).trans (by decide)

end P24.Ang
