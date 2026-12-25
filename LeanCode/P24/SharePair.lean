import P24.SharePol
import P24.SharePairA
/-!
# The nonadjacent pairs

`qP` is the polynomial in `x` whose coefficients are the lanes of `qN`; `nbx_sound`: on the interval `[a, b]` (unit `2^-30`) of the chord
`r = √(2 - 2t)` the number `1 + r (2 C(t) - P/10^9)` is nonnegative.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Price
open Finset MvPolynomial P24.PC P24.PriceCalc
noncomputable section
/-! ### Residues modulo `2^38400` -/
abbrev Rp := ZMod P24.PC.ML'
theorem ML'_eq : ML' = 2^38400 := r_pw _
theorem rd_c (a : ℕ) : ((rd 38400 a : ℕ) : Rp) = a := by rw [rd_eq, ← ML'_eq]; exact ZMod.natCast_mod a ML'
theorem rd_le (a : ℕ) : rd 38400 a ≤ ML' := by
  rw [rd_eq, ← ML'_eq]; exact (Nat.mod_lt _ (by rw [ML'_eq]; exact Nat.two_pow_pos _)).le
def KNr (n C q : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih C q => (Nat.sub (Nat.add (Nat.shiftLeft (Nat.land C 20282409603651670423947251286015) q) ML') (Nat.shiftLeft 1 (Nat.add 95 q))) :: ih (Nat.shiftRight C 104) (Nat.sub q 63)) n C q
theorem KN_def (C : ℕ) : KN C = KNr 15 C 882 := rfl
theorem KNr_succ (n C q : ℕ) : KNr (n + 1) C q =
    (Nat.sub (Nat.add (Nat.shiftLeft (Nat.land C 20282409603651670423947251286015) q) ML') (Nat.shiftLeft 1 (Nat.add 95 q))) :: KNr n (Nat.shiftRight C 104) (Nat.sub q 63) := rfl
theorem hrN_cons (K : ℕ) (l : List ℕ) (W : ℕ) :
    hrN (K :: l) W = rd 38400 (Nat.sub (Nat.add (Nat.add (Nat.shiftLeft (hrN l W) 63) K) ML') (rd 38400 (Nat.mul (hrN l W) W))) := rfl
theorem hrN_step (K : ℕ) (l : List ℕ) (W : ℕ) : ((hrN (K :: l) W : ℕ) : Rp) = (hrN l W : ℕ) * (2^63 - (W : ℕ)) + (K : ℕ) := by
  rw [hrN_cons, rd_c, r_sub, r_add, r_add, r_shl, r_mul, Nat.cast_sub ((rd_le _).trans (Nat.le_add_left _ _)), rd_c, Nat.cast_add, ZMod.natCast_self]
  push_cast; ring
theorem hrN_c (W : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ) (q : ℕ) (hd : ∀ m, d m < 2^104) (hq : q ≤ 882),
    ((hrN (KNr n (∑ m ∈ range n, d m * (2^104)^m) q) W : ℕ) : Rp) = ((∑ m ∈ range n, ((d m : ℤ) - 2^95) * 2^(q - 63 * m) * (2^63 - (W : ℤ))^m : ℤ) : Rp) := by
  intro n
  induction n with
  | zero => intro d q _ _; simp only [range_zero, sum_empty, Int.cast_zero]; exact Nat.cast_zero
  | succ n ih =>
    intro d q hd hq
    have e : ((Nat.sub (Nat.add (Nat.shiftLeft (d 0) q) ML') (Nat.shiftLeft 1 (Nat.add 95 q)) : ℕ) : Rp) = (((d 0 : ℤ) - 2^95) * 2^q : ℤ) := by
      have le : 1 * 2^(95 + q) ≤ d 0 * 2^q + ML' := by
        rw [one_mul, ML'_eq]
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_add_left _ _)
      rw [r_sub, r_add, r_add, r_shl, r_shl, Nat.cast_sub le, Nat.cast_add, ZMod.natCast_self]
      push_cast; rw [pow_add]; ring
    rw [KNr_succ, hrN_step, r_and, and_m104, (ev_low d hd).1, r_shr, Nat.shiftRight_eq_div_pow, (ev_low d hd).2, ih (fun m => d (m + 1)) (Nat.sub q 63) (fun m => hd _) ((Nat.sub_le _ _).trans hq), e,
      sum_range_succ' _ n, Int.cast_add, mul_zero, Nat.sub_zero, pow_zero, mul_one]
    refine congrArg (· + _) ?_
    rw [show ((2:Rp)^63 - (W : ℕ)) = ((2^63 - (W : ℤ) : ℤ) : Rp) by push_cast; rfl, ← Int.cast_mul]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [r_sub, show q - 63 - 63 * m = q - 63 * (m + 1) by omega, pow_succ]; ring
/-- the sum in `qN` -/
def hS (c : ℕ → ℤ) (V : ℤ) : ℤ := ∑ m ∈ range 15, c m * 2^(882 - 63 * m) * (2^63 - V)^m
theorem hrN_cw {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) (W : ℕ) : ((hrN (KN C) W : ℕ) : Rp) = ((hS c W : ℤ) : Rp) := by
  obtain ⟨d, dv, dl, e⟩ := h.nat
  rw [KN_def, e, hrN_c W 15 d 882 dl le_rfl, hS]
  congr 1
  exact sum_congr rfl fun m _ => by rw [dv]; ring
theorem YD_lt : P24.PC.YD < 2^73 := by decide +kernel
theorem qN_c {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {P : ℕ} (hP : P < 2^64) (V : ℕ) :
    ((qN (KN C) P V : ℕ) : Rp) = ((10^9 * (P24.PC.YD : ℤ) * 2^913 + V * (2 * 10^9 * hS c ((V : ℤ) * V) - P * P24.PC.YD * 2^882) + 2^1267 * ∑ e ∈ range 30, 2^(1280 * e) : ℤ) : Rp) := by
  have le : P * P24.PC.YD * 2^882 ≤ ML' := by
    rw [ML'_eq]
    calc _ ≤ 2^64 * 2^73 * 2^882 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP.le YD_lt.le)
      _ = 2^(64 + 73 + 882) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have H := hrN_cw h (V * V)
  rw [Nat.cast_mul] at H
  rw [show qN (KN C) P V = rd 38400 (Nat.add (Nat.add (Nat.shiftLeft (Nat.mul 1000000000 P24.PC.YD) 913) (Nat.mul V (Nat.add (Nat.mul 2000000000 (hrN (KN C) (Nat.mul V V)))
    (Nat.sub ML' (Nat.shiftLeft (Nat.mul P P24.PC.YD) 882))))) (Nat.shiftLeft (ones 1280 30) 1267)) from rfl, rd_c]
  rw [ones_eq (by norm_num)]
  simp only [r_add, r_mul, r_shl, r_sub]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul V, Nat.cast_add, Nat.cast_sub le, ZMod.natCast_self, Nat.cast_mul 2000000000, H, Nat.cast_mul _ (2^1267), Nat.cast_sum]
  generalize hS c _ = s
  generalize P24.PC.YD = y
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Int.cast_ofNat, Nat.cast_ofNat]
  have n1 : (1000000000 : Rp) = 10^9 := by norm_num
  have n2 : (2000000000 : Rp) = 2 * 10^9 := by norm_num
  rw [n1, n2]; ring

/-! ### The polynomial -/
def Lp (a b : ℕ) : Pol := C ((a + b : ℕ) : ℤ) + C ((b - a : ℕ) : ℤ) * X 0
def qP (c : ℕ → ℤ) (P a b : ℕ) : Pol :=
  C (10^9 * (P24.PC.YD : ℤ) * 2^913) + Lp a b * (C (2 * 10^9) * ∑ m ∈ range 15, C (c m * 2^(882 - 63 * m)) * (C (2^63) - Lp a b * Lp a b)^m - C ((P : ℤ) * P24.PC.YD * 2^882))
theorem Lp_uq (a b : ℕ) : Uq (Lp a b) := (Uq.C _).add ((Uq.C _).mul Uq.X)
theorem qP_uq (c : ℕ → ℤ) (P a b : ℕ) : Uq (qP c P a b) :=
  (Uq.C _).add ((Lp_uq a b).mul (((Uq.C _).mul (Uq.sum _ _ fun m _ => (Uq.C _).mul (((Uq.C _).sub ((Lp_uq a b).mul (Lp_uq a b))).pow m))).sub (Uq.C _)))
theorem Lp_bd {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2^32) : Bd (Lp a b) 1 (2^33) := by
  refine ((Bd.C _).add ((Bd.C _).mul (Bd.X 0))).mono (by norm_num) ?_
  simp only [Int.natAbs_natCast]; omega
theorem ev_qP (c : ℕ → ℤ) (P a b : ℕ) (V : ℕ) (hV : V = (a + b) + (b - a) * 2^1280) :
    ev 30 1280 (qP c P a b) = 10^9 * (P24.PC.YD : ℤ) * 2^913 + V * (2 * 10^9 * hS c ((V : ℤ) * V) - P * P24.PC.YD * 2^882) := by
  have e : ev 30 1280 (Lp a b) = (V : ℤ) := by
    rw [Lp, map_add, map_mul, ev_C, ev_C, ev_X0, hV, Nat.cast_add (a + b), Nat.cast_mul, Nat.cast_pow]; rfl
  have g : ∀ (k0 k1 k2 : ℤ) (S : Pol), ev 30 1280 (C k0 + Lp a b * (C k1 * S - C k2)) = k0 + V * (k1 * ev 30 1280 S - k2) := by
    intro k0 k1 k2 S; rw [map_add, map_mul, map_sub, map_mul, e, ev_C, ev_C, ev_C]
  rw [qP, g, map_sum, hS]
  congr 4
  refine sum_congr rfl fun m _ => ?_
  generalize c m * 2^(882 - 63 * m) = k
  rw [map_mul, map_pow, map_sub, map_mul, e, ev_C, ev_C]
set_option exponentiation.threshold 1300 in
theorem qP_bd {c : ℕ → ℤ} (hc : ∀ m, |c m| ≤ 2^95) {P a b : ℕ} (hP : P < 2^64) (hab : a ≤ b) (hb : b ≤ 2^32) : Bd (qP c P a b) (30 - 1) (2^1200) := by
  have L := Lp_bd hab hb
  have y := YD_lt
  have s : Bd (∑ m ∈ range 15, C (c m * 2^(882 - 63 * m)) * (C (2^63) - Lp a b * Lp a b)^m : Pol) 28 (15 * 2^1033) := by
    refine (Bd.sum _ _ 28 (fun _ => 2^1033) fun m hm => ?_).mono le_rfl (by rw [sum_const, card_range, smul_eq_mul])
    have m14 : m ≤ 14 := by have := mem_range.mp hm; omega
    have z : Bd (C (2^63) - Lp a b * Lp a b) 2 (2^67) := ((Bd.C _).sub (L.mul L)).mono (by norm_num) (by norm_num)
    refine ((Bd.C _).mul (z.pow m)).mono (by omega) ?_
    have q : (c m).natAbs ≤ 2^95 := by have := hc m; zify; exact this
    rw [Int.natAbs_mul, Int.natAbs_pow]
    calc _ ≤ 2^95 * 2^(882 - 63 * m) * (2^67)^m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
      _ = 2^(95 + (882 - 63 * m) + 67 * m) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : P * P24.PC.YD ≤ 2^64 * 2^73 := Nat.mul_le_mul hP.le y.le
  have g : ∀ (k0 k1 k2 : ℤ), k0.natAbs ≤ 10^9 * 2^73 * 2^913 → k1.natAbs ≤ 2 * 10^9 → k2.natAbs ≤ 2^64 * 2^73 * 2^882 → ∀ S : Pol, Bd S 28 (15 * 2^1033) → Bd (C k0 + Lp a b * (C k1 * S - C k2)) (30 - 1) (2^1200) := by
    intro k0 k1 k2 h0 h1 h2 S s
    refine ((Bd.C _).add (L.mul (((Bd.C _).mul s).sub (Bd.C _)))).mono (by norm_num) ?_
    calc _ ≤ (10^9 * 2^73) * 2^913 + 2^33 * ((2 * 10^9) * (15 * 2^1033) + (2^64 * 2^73) * 2^882) := by gcongr
      _ ≤ _ := by norm_num
  refine g _ _ _ ?_ (by norm_num) ?_ _ s
  · rw [show (10^9 * (P24.PC.YD : ℤ) * 2^913) = ((10^9 * P24.PC.YD * 2^913 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y.le)
  · rw [show ((P : ℤ) * (P24.PC.YD : ℤ) * 2^882) = ((P * P24.PC.YD * 2^882 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ h1

/-! ### One interval -/
set_option exponentiation.threshold 40000 in
theorem J329_eq : J329 = ls 1280 (Ico 3 30) := by decide +kernel
theorem orb_iff {a b : Bool} : orb a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [orb, r_cnd]
theorem quad_nonneg {c0 c1 m x : ℝ} (h0 : 0 ≤ c0) (hx : |x| ≤ 1)
    (h : (0 ≤ m ∧ (|c1| * |c1| ≤ 4 * c0 * m ∨ |c1| ≤ c0 ∨ (2 * m ≤ |c1| ∧ |c1| ≤ c0 + m))) ∨ (m ≤ 0 ∧ |c1| - m ≤ c0)) : 0 ≤ c0 + c1 * x + m * x^2 := by
  have k : -(|c1| * |x|) ≤ c1 * x := by rw [← abs_mul]; exact neg_abs_le _
  have u0 := abs_nonneg x
  have a0 := abs_nonneg c1
  rw [← sq_abs x]
  generalize |x| = u at *
  suffices 0 ≤ c0 - |c1| * u + m * u^2 by linarith
  generalize |c1| = a at *
  rcases h with ⟨m0, h | h | ⟨h1, h2⟩⟩ | ⟨m0, h⟩
  · rcases m0.eq_or_lt with rfl | m0
    · have : a = 0 := by nlinarith
      rw [this]; linarith
    · have : 0 ≤ 4 * m * (c0 - a * u + m * u^2) := by nlinarith [sq_nonneg (2 * m * u - a)]
      exact nonneg_of_mul_nonneg_right this (by linarith)
  · nlinarith [mul_nonneg m0 (sq_nonneg u)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ a - m * (1 + u) by nlinarith)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr m0) (show 0 ≤ 1 - u^2 by nlinarith)]
theorem acc_sound {O d0 d1 d2 s : ℕ} (h : acc O d0 d1 d2 s = true) {c0 c1 c2 : ℤ} (e0 : (d0 : ℤ) = c0 + O) (e1 : (d1 : ℤ) = c1 + O) (e2 : (d2 : ℤ) = c2 + O)
    {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ (c0 : ℝ) + c1 * x + (c2 - s) * x^2 := by
  unfold acc at h
  rw [r_bt] at h
  obtain ⟨h0, h⟩ := h
  have h0 := r_ble.mp h0
  dsimp only at h
  have a : ((dst d1 O : ℕ) : ℤ) = |c1| := by
    rw [dst, r_add, r_sub, r_sub]; rcases le_total 0 c1 with g | g
    · rw [abs_of_nonneg g]; omega
    · rw [abs_of_nonpos g]; omega
  have c : ((Nat.sub d0 O : ℕ) : ℤ) = c0 := by rw [r_sub]; omega
  generalize dst d1 O = A at h a
  generalize Nat.sub d0 O = B at h c
  have a' : (A : ℝ) = |(c1 : ℝ)| := by rw [← Int.cast_abs, ← a]; rfl
  have c' : (B : ℝ) = (c0 : ℝ) := by rw [← c]; rfl
  refine quad_nonneg (by rw [← c']; exact Nat.cast_nonneg _) hx ?_
  rw [← a', ← c']
  rw [r_cnd] at h
  split_ifs at h with g
  · left
    have g := r_ble.mp g
    rw [r_add] at g
    have mm : ((Nat.sub d2 (Nat.add O s) : ℕ) : ℤ) = c2 - s := by rw [r_sub, r_add]; omega
    generalize Nat.sub d2 (Nat.add O s) = M at h mm
    have mm' : (M : ℝ) = (c2 : ℝ) - s := by have := congrArg (Int.cast : ℤ → ℝ) mm; push_cast at this; exact this
    rw [← mm']
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [orb_iff, orb_iff, r_bt, r_ble, r_ble, r_ble, r_ble] at h
    simp only [r_mul, r_add] at h
    rcases h with h | h | ⟨h1, h2⟩
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · right
    have g : ¬ (O + s ≤ d2) := fun k => g (r_ble.mpr k)
    have h := r_ble.mp h
    rw [r_add, r_sub, r_add] at h
    have p1 : c2 - (s : ℤ) ≤ 0 := by omega
    have p2 : (A : ℤ) - (c2 - s) ≤ B := by omega
    exact ⟨by exact_mod_cast p1, by exact_mod_cast p2⟩
/-- the polynomial is nonnegative -/
theorem nbx_poly {C : ℕ} {c : ℕ → ℤ} (h : Cw C c) {P a b : ℕ} (hP : P < 2^64) (hab : a ≤ b) (hb : b ≤ 2^32) (k : nbx (KN C) P a b = true) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ at' (fun _ => x) (qP c P a b) := by
  have bd := qP_bd h.bd hP hab hb
  have B : Bal 30 1280 30 (qP c P a b) (qN (KN C) P (Nat.add (Nat.add a b) (Nat.shiftLeft (Nat.sub b a) 1280))) := by
    have V : Nat.add (Nat.add a b) (Nat.shiftLeft (Nat.sub b a) 1280) = (a + b) + (b - a) * 2^1280 := by rw [r_add, r_add, r_shl, r_sub]
    have q := qN_c h hP (Nat.add (Nat.add a b) (Nat.shiftLeft (Nat.sub b a) 1280))
    rw [← ev_qP c P a b _ V] at q
    generalize Nat.add (Nat.add a b) (Nat.shiftLeft (Nat.sub b a) 1280) = W at q ⊢
    have m : qN (KN C) P W % 2^(1280 * 30) = qN (KN C) P W := by
      have : ∃ z, qN (KN C) P W = rd 38400 z := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ := this
      rw [hz, rd_eq, show 1280 * 30 = 38400 from rfl, Nat.mod_mod]
    rw [← m]
    refine Bal.of_mod (D := 30) (w := 1280) (M := 2^1200) (by norm_num) (qP_uq c P a b) bd (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by norm_num)) ?_
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff, ML'_eq] at q
    exact q
  unfold nbx at k
  dsimp only at k
  rw [J329_eq, B.nrs (by norm_num) (by norm_num) (S := Ico 3 30) (by intro e he; simp at he ⊢; omega)] at k
  have O : ((Nat.shiftLeft 1 1267 : ℕ) : ℤ) = 2^(1280 - 13) := by rw [r_shl, one_mul, Nat.cast_pow]; rfl
  have r := acc_sound k (c0 := cf 30 (qP c P a b) 0) (c1 := cf 30 (qP c P a b) 1) (c2 := cf 30 (qP c P a b) 2)
    (by rw [O]; exact B.dig (by norm_num) (by norm_num)) (by rw [O]; exact B.dig (by norm_num) (by norm_num)) (by rw [O]; exact B.dig (by norm_num) (by norm_num)) hx
  rw [(qP_uq c P a b).at (D := 30) (n := 30) (fun m hm => Nat.lt_succ_of_le (bd.1 m hm))]
  generalize cf 30 (qP c P a b) = f at r ⊢
  have t := tail_le (fun e => (f e : ℝ)) 3 30 hx
  have s : ((∑ e ∈ Ico 3 30, (f e).natAbs : ℕ) : ℝ) = ∑ e ∈ Ico 3 30, |(f e : ℝ)| := by
    rw [Nat.cast_sum]; exact sum_congr rfl fun e _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [s] at r
  have n : 0 ≤ ∑ e ∈ Ico 3 30, |(f e : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have u : |x|^3 ≤ x^2 := by rw [← sq_abs x]; exact pow_le_pow_of_le_one (abs_nonneg _) hx (by norm_num)
  have w := mul_le_mul_of_nonneg_left u n
  have z := (abs_le.mp t).1
  rw [← sum_range_add_sum_Ico _ (show 3 ≤ 30 by norm_num), sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  linarith
theorem hS_real (c : ℕ → ℤ) (t : ℝ) : ∑ m ∈ range 15, (c m : ℝ) * 2^(882 - 63 * m) * (2^63 * t)^m = 2^882 * ∑ m ∈ range 15, (c m : ℝ) * t^m := by
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have m14 : 63 * m ≤ 882 := by have := mem_range.mp hm; omega
  have e : (2:ℝ)^882 = 2^(882 - 63 * m) * (2^63)^m := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel m14]
  rw [e, mul_pow]; ring
theorem YD_pos : (0:ℝ) < ((P24.PC.YD : ℕ) : ℝ) := by rw [YD_eq]; positivity
theorem at_qP (c : ℕ → ℤ) {P a b : ℕ} (hab : a ≤ b) (x r : ℝ) (hr : 2^31 * r = (a + b) + (b - a) * x) :
    at' (fun _ => x) (qP c P a b) = 10^9 * ((P24.PC.YD : ℕ) : ℝ) * 2^913 * (1 + r * (2 * cpv c P24.PC.YD (1 - r^2/2) - P / 10^9)) := by
  have e : at' (fun _ => x) (Lp a b) = 2^31 * r := by
    rw [Lp, map_add, map_mul, at_C, at_C, at_X, hr, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hab, Nat.cast_add]
  have g : ∀ (k0 k1 k2 : ℤ) (S : Pol), at' (fun _ => x) (C k0 + Lp a b * (C k1 * S - C k2)) = k0 + 2^31 * r * (k1 * at' (fun _ => x) S - k2) := by
    intro k0 k1 k2 S; rw [map_add, map_mul, map_sub, map_mul, e, at_C, at_C, at_C]
  have s : at' (fun _ => x) (∑ m ∈ range 15, C (c m * 2^(882 - 63 * m)) * (C (2^63) - Lp a b * Lp a b)^m) = 2^882 * ∑ m ∈ range 15, (c m : ℝ) * (1 - r^2/2)^m := by
    rw [← hS_real, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul _ (C _) (_ ^ _), map_pow, map_sub, map_mul _ (Lp a b) (Lp a b), e, at_C, at_C, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
    congr 2; ring
  rw [qP, g, s, cpv]
  have y := YD_pos.ne'
  have p : (2:ℝ)^913 = 2^31 * 2^882 := by rw [← pow_add]
  generalize ∑ m ∈ range 15, (c m : ℝ) * (1 - r^2/2)^m = S
  push_cast
  rw [p]
  generalize ((P24.PC.YD : ℕ) : ℝ) = yd at y ⊢
  generalize (2:ℝ)^882 = H
  field_simp
  ring
section
variable {K : ℕ} {c : ℕ → ℤ} (h : Cw K c) {P : ℕ} (hP : P < 2^64)
include h hP
/-- the polynomial bound on one interval; `rho = 2^30 r` -/
theorem nbx_sound {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2^32) (k : nbx (KN K) P a b = true) {r : ℝ} (h1 : (a : ℝ) ≤ 2^30 * r) (h2 : 2^30 * r ≤ b) :
    0 ≤ 1 + r * (2 * cpv c P24.PC.YD (1 - r^2/2) - P / 10^9) := by
  have pos : (0:ℝ) < 10^9 * ((P24.PC.YD : ℕ) : ℝ) * 2^913 := mul_pos (mul_pos (by norm_num) YD_pos) (pow_pos (by norm_num) _)
  refine nonneg_of_mul_nonneg_right (a := 10^9 * ((P24.PC.YD : ℕ) : ℝ) * 2^913) ?_ pos
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rcases hab'.eq_or_lt with g | g
  · rw [← at_qP c (P := P) hab 0 r (by rw [mul_zero]; linarith)]
    exact nbx_poly h hP hab hb k (by simp)
  · have q : 0 < (b : ℝ) - a := by linarith
    rw [← at_qP c (P := P) hab ((2^31 * r - (a + b)) / (b - a)) r (by field_simp; ring)]
    refine nbx_poly h hP hab hb k ?_
    rw [abs_le, le_div_iff₀ q, div_le_iff₀ q]; constructor <;> linarith
theorem nbs_sound {hi : ℕ} {r : ℝ} (h2 : 10000 * (2^30 * r)^2 ≤ (hi : ℝ) * 2^60) : ∀ (es : List ℕ) (a : ℕ), nbs (KN K) P hi es a = true → bdl es = true →
    (a : ℝ) ≤ 2^30 * r → (es = [] → (a : ℝ) < 2^30 * r) → 0 ≤ 1 + r * (2 * cpv c P24.PC.YD (1 - r^2/2) - P / 10^9) := by
  intro es
  induction es with
  | nil =>
    intro a k _ _ h1
    have k := r_ble.mp (show Nat.ble (Nat.shiftLeft hi 60) (Nat.mul 10000 (Nat.mul a a)) = true from k)
    rw [r_shl, r_mul, r_mul] at k
    have k' : (hi : ℝ) * 2^60 ≤ 10000 * (a * a) := by exact_mod_cast k
    have := h1 rfl
    have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith
  | cons b es ih =>
    intro a k d h1 _
    obtain ⟨k1, k⟩ := bt_and (show bt (Nat.ble a b) (bt (nbx (KN K) P a b) (nbs (KN K) P hi es b)) = true from k)
    obtain ⟨k2, k3⟩ := bt_and k
    rw [bdl, List.all_cons, Bool.and_eq_true] at d
    rcases le_or_gt (2^30 * r) (b : ℝ) with g | g
    · exact nbx_sound h hP (r_ble.mp k1) (r_ble.mp d.1) k2 h1 g
    · exact ih b k3 d.2 g.le fun _ => g
theorem nprice_sound {lo hi : ℕ} (hl : lo < hi) {es : List ℕ} (k : nprice K P lo hi es = true) (d : bdl es = true) {t : ℝ} (h1 : (lo : ℝ) ≤ 10000 * (2 - 2 * t))
    (h2 : 10000 * (2 - 2 * t) ≤ (hi : ℝ)) (ht : t < 1) : (P : ℝ) / 10^9 ≤ pot t + 2 * cpv c P24.PC.YD t := by
  have r0 : 0 < √(2 - 2 * t) := Real.sqrt_pos.mpr (by linarith)
  have r2 : √(2 - 2 * t)^2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have key : 0 ≤ 1 + √(2 - 2 * t) * (2 * cpv c P24.PC.YD (1 - √(2 - 2 * t)^2/2) - P / 10^9) := by
    cases es with
    | nil => exact absurd k (by simp [nprice])
    | cons a es =>
      obtain ⟨k1, k2⟩ := bt_and (show bt (Nat.ble (Nat.mul 10000 (Nat.mul a a)) (Nat.shiftLeft lo 60)) (nbs (KN K) P hi es a) = true from k)
      rw [bdl, List.all_cons, Bool.and_eq_true] at d
      have k1 := r_ble.mp k1
      rw [r_shl, r_mul, r_mul] at k1
      have k1' : 10000 * ((a:ℝ) * a) ≤ (lo : ℝ) * 2^60 := by exact_mod_cast k1
      have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
      have sq : (2^30 * √(2 - 2 * t))^2 = 2^60 * (2 - 2 * t) := by rw [mul_pow, r2, ← pow_mul]
      have u : (a:ℝ) ≤ 2^30 * √(2 - 2 * t) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [sq]; nlinarith
      refine nbs_sound h hP (hi := hi) (by rw [sq]; nlinarith) es a k2 d.2 u fun e => ?_
      subst e
      have k3 := r_ble.mp (show Nat.ble (Nat.shiftLeft hi 60) (Nat.mul 10000 (Nat.mul a a)) = true from k2)
      rw [r_shl, r_mul, r_mul] at k3
      exact absurd (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (k3.trans k1) (Nat.lt_succ_self _) |> fun _ => (Nat.mul_lt_mul_of_pos_right hl (Nat.two_pow_pos 60)).trans_le (k3.trans k1))) (lt_irrefl _)
  rw [r2, show 1 - (2 - 2 * t)/2 = t by ring] at key
  rw [pot]
  generalize √(2 - 2 * t) = r at r0 key ⊢
  have : 0 ≤ (1 + r * (2 * cpv c P24.PC.YD t - P / 10^9)) / r := div_nonneg key r0.le
  have e : (1 + r * (2 * cpv c P24.PC.YD t - P / 10^9)) / r = 1 / r + (2 * cpv c P24.PC.YD t - P / 10^9) := by field_simp
  rw [e] at this; linarith
end
theorem nthL_mem {α : Type} (d : α) (l : List α) (x : α) (hx : x ∈ l) : ∃ k < l.length, nthL d l k = x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨k, hk, e⟩ := ih hx
      exact ⟨k + 1, Nat.succ_lt_succ hk, e⟩
/-- the prices of the nonadjacent pairs -/
theorem pairP : ∀ T ∈ T24.Price.tbs, PairP T := by
  intro T hT e he
  obtain ⟨k, hk, ek⟩ := nthL_mem n0 T.non e he
  obtain ⟨g, ok, d0, d1, d2, d3⟩ := pairB_all T hT k (Nat.zero_le k) hk
  rw [ek] at ok
  have ne := List.all_eq_true.mp (List.all_eq_true.mp ne_ok T hT) e he
  simp only [Bool.and_eq_true, r_blt] at ne
  obtain ⟨ha, hb, p0, p1, p2, p3⟩ := ne
  obtain ⟨o0, ok⟩ := bt_and ok
  obtain ⟨o1, ok⟩ := bt_and ok
  obtain ⟨o2, o3⟩ := bt_and ok
  have go : ∀ {m p lo hi : ℕ} {es : List ℕ}, m ≤ 3 → p < 2^64 → lo < hi → nprice (T24.Price.polN T m e.a e.b) p lo hi es = true → bdl es = true → ∀ t : ℝ, (lo : ℝ) ≤ 10000 * (2 - 2 * t) →
      10000 * (2 - 2 * t) ≤ (hi : ℝ) → t < 1 → (p : ℝ) / 10^9 ≤ pot t - 2 * leg T (Zm T m e.a e.b) t := by
    intro m p lo hi es hm hp hl ok d t h1 h2 h3
    obtain ⟨c, cw, cv⟩ := polN_spec hT hm ha hb
    have := nprice_sound cw hp hl ok d h1 h2 h3
    rw [cv t] at this; linarith
  refine ⟨fun t h1 h2 => go (by norm_num) p0 (by norm_num) o0 d0 t ?_ ?_ ?_, fun t h1 h2 => go (by norm_num) p1 (by norm_num) o1 d1 t ?_ ?_ ?_,
    fun t h1 h2 => go (by norm_num) p2 (by norm_num) o2 d2 t ?_ ?_ ?_, fun t h1 h2 => go (by norm_num) p3 (by norm_num) o3 d3 t ?_ ?_ ?_⟩ <;> push_cast <;> linarith
end
end P24.Price
