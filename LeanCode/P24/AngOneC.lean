import P24.AngOneB

/-! # The one-variable part of a face function between two nodes, with the integers of the tables -/
namespace P24.Ang
open T24.One P24.Curv

/-- coefficient of `P_l` -/
noncomputable def al (x : ℕ → ℕ) (l : ℕ) : ℝ := (2^34 - (x l : ℝ)) / 2^34
/-- `s - Σ G_l P_l` -/
noncomputable def gf (x : ℕ → ℕ) (u : ℝ) : ℝ :=
  sf u + (al x 0 * Lp 0 u + al x 1 * Lp 1 u + al x 2 * Lp 2 u + al x 3 * Lp 3 u + al x 4 * Lp 4 u + al x 5 * Lp 5 u)
/-- the off-diagonal Gram entries are bounded -/
def Gam (x : ℕ → ℕ) : Prop := ∀ l < 6, |(2^34:ℤ) - x l| ≤ at' gam l * 2^28

theorem castG {x : ℕ → ℕ} (h : Gam x) {l : ℕ} (hl : l < 6) : |(2^34:ℝ) - x l| ≤ at' gam l * 2^28 := by
  have t := (Int.cast_le (R := ℝ)).mpr (h l hl)
  rw [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast] at t
  exact t
theorem al_le {x : ℕ → ℕ} (h : Gam x) {l : ℕ} (hl : l < 6) : |al x l| ≤ (at' gam l : ℝ) / 64 := by
  have : |(2^34:ℝ) - x l| ≤ at' gam l * 2^28 := castG h hl
  unfold al; rw [abs_div, abs_of_pos (show (0:ℝ) < 2^34 by positivity), div_le_iff₀ (by positivity)]
  refine this.trans (le_of_eq ?_); ring
theorem xn_ne (n : ℕ) : (at' T24.One.X n : ℝ) / ((10000:ℤ):ℝ) = xn n := by unfold xn; norm_num

theorem half_of {A K : ℝ} (k : 0 < K) (h : 2 * (A * K) ≤ K) : A ≤ 1/2 := by
  have : (2 * A) * K ≤ 1 * K := by linarith
  have := le_of_mul_le_mul_right this k
  linarith
theorem UL_val {l n : ℕ} (hl : l < 6) (hn : n < 26) : |(tb UL l n : ℝ) - 2^21 * Lp l (xn n)| ≤ 1/2 := by
  have h := rg_iff.mp vals l hl
  simp only [Bool.and_eq_true] at h
  have h1 := of_decide_eq_true (rg_iff.mp h.1 n hn)
  have e := ev_pe (P16.getD l []) (at' T24.One.X n) 10000 (by intro e; have := P16_len l hl; rw [e] at this; simp at this) (by norm_num)
  rw [P16_len l hl, xn_ne, show l + 2 - 1 = l + 1 from rfl] at e
  have k : (0:ℝ) < 16 * 10000^(l+1) := by positivity
  have ab_eq (a : ℤ) : ((ab a : ℤ) : ℝ) = |(a:ℝ)| := by unfold ab; split_ifs with q <;> [rw [abs_of_neg (by exact_mod_cast q)]; rw [abs_of_nonneg (by exact_mod_cast not_lt.mp q)]] <;> push_cast <;> rfl
  have h2 : (2:ℝ) * ((ab (tb UL l n * (16 * 10000^(l+1)) - 2^21 * T24.One.ev (P16.getD l []) (at' T24.One.X n) 10000) : ℤ) : ℝ) ≤ 16 * 10000^(l+1) := by exact_mod_cast h1
  rw [ab_eq, Int.cast_sub, Int.cast_mul (2^21), e] at h2
  have f : ((tb UL l n * (16 * 10000^(l+1)) : ℤ) : ℝ) - ((2^21 : ℤ) : ℝ) * (((10000:ℤ):ℝ)^(l+1) * pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) (xn n)) = (tb UL l n - 2^21 * Lp l (xn n)) * (16 * 10000^(l+1)) := by unfold Lp; push_cast; ring
  rw [f, abs_mul, abs_of_pos k] at h2
  exact half_of k h2
theorem DL_val {l n : ℕ} (hl : l < 6) (hn : n ∈ ivs) : |(tb DL l n : ℝ) - 2^27 * ((Lp l (xn n) + Lp l (xn (n+1)))/2 - Lp l ((xn n + xn (n+1))/2))| ≤ 1/2 := by
  have h := rg_iff.mp vals l hl
  simp only [Bool.and_eq_true] at h
  have h1 := of_decide_eq_true (List.all_eq_true.mp h.2 n hn)
  have ne : P16.getD l [] ≠ [] := by intro e; have := P16_len l hl; rw [e] at this; simp at this
  have e1 := ev_pe (P16.getD l []) (at' T24.One.X n) 10000 ne (by norm_num)
  have e2 := ev_pe (P16.getD l []) (at' T24.One.X (n+1)) 10000 ne (by norm_num)
  have e3 := ev_pe (P16.getD l []) (at' T24.One.X n + at' T24.One.X (n+1)) 20000 ne (by norm_num)
  rw [P16_len l hl, xn_ne, show l + 2 - 1 = l + 1 from rfl] at e1 e2
  have mid : (((at' T24.One.X n + at' T24.One.X (n+1) : ℤ)) : ℝ) / ((20000:ℤ):ℝ) = (xn n + xn (n+1))/2 := by unfold xn; push_cast; ring
  rw [P16_len l hl, mid, show l + 2 - 1 = l + 1 from rfl] at e3
  have k : (0:ℝ) < 32 * 20000^(l+1) := by positivity
  have ab_eq (a : ℤ) : ((ab a : ℤ) : ℝ) = |(a:ℝ)| := by unfold ab; split_ifs with q <;> [rw [abs_of_neg (by exact_mod_cast q)]; rw [abs_of_nonneg (by exact_mod_cast not_lt.mp q)]] <;> push_cast <;> rfl
  have h2 : (2:ℝ) * ((ab (tb DL l n * (32 * 20000^(l+1)) - 2^27 * (2^(l+1) * (T24.One.ev (P16.getD l []) (at' T24.One.X n) 10000 + T24.One.ev (P16.getD l []) (at' T24.One.X (n+1)) 10000)
      - 2 * T24.One.ev (P16.getD l []) (at' T24.One.X n + at' T24.One.X (n+1)) 20000)) : ℤ) : ℝ) ≤ 32 * 20000^(l+1) := by exact_mod_cast h1
  rw [ab_eq] at h2
  rw [Int.cast_sub, Int.cast_mul (2^27), Int.cast_sub, Int.cast_mul (2^(l+1)), Int.cast_add, Int.cast_mul 2, e1, e2, e3] at h2
  have p : (20000:ℝ)^(l+1) = 2^(l+1) * 10000^(l+1) := by rw [← mul_pow]; norm_num
  have f : ((tb DL l n * (32 * 20000^(l+1)) : ℤ) : ℝ) - ((2^27 : ℤ) : ℝ) * (((2^(l+1) : ℤ) : ℝ) * (((10000:ℤ):ℝ)^(l+1) * pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) (xn n) + ((10000:ℤ):ℝ)^(l+1) * pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) (xn (n+1)))
      - ((2:ℤ):ℝ) * (((20000:ℤ):ℝ)^(l+1) * pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) ((xn n + xn (n+1))/2)))
      = (tb DL l n - 2^27 * ((Lp l (xn n) + Lp l (xn (n+1)))/2 - Lp l ((xn n + xn (n+1))/2))) * (32 * 20000^(l+1)) := by unfold Lp; push_cast; rw [p]; ring
  rw [f, abs_mul, abs_of_pos k] at h2
  exact half_of k h2

/-- rounding of a table times the coefficients -/
theorem rnd {x : ℕ → ℕ} (h : Gam x) {l : ℕ} (hl : l < 6) {t v : ℝ} (ht : |t - v| ≤ 1/2) :
    |(2^34 - (x l : ℝ)) * t - 2^34 * (al x l * v)| ≤ ((at' gam l : ℤ) : ℝ) * 2^27 := by
  have a := castG h hl
  have e : (2^34 - (x l : ℝ)) * t - 2^34 * (al x l * v) = (2^34 - (x l : ℝ)) * (t - v) := by unfold al; field_simp
  rw [e, abs_mul]
  have := mul_le_mul a ht (abs_nonneg _) ((abs_nonneg _).trans a)
  exact this.trans (le_of_eq (by ring))

theorem gam_sum : at' gam 0 + at' gam 1 + at' gam 2 + at' gam 3 + at' gam 4 + at' gam 5 = 74 := by decide

/-- values at a node -/
theorem node_val {x : ℕ → ℕ} (h : Gam x) {n m : ℕ} (hn : n < 26) (hb : at' U0 n * 2^20 + at' sig m + rd * 2^20 ≤ at' gl n) :
    (at' U0 n : ℝ) + ls UL x n + (at' sig m : ℝ)/2^20 + 1 ≤ 2^55 * gf x (xn n) := by
  have s := (s_lo hn).1
  have b : (at' U0 n : ℝ) * 2^20 + at' sig m + (74 * 2^27 + 1) * 2^20 ≤ at' gl n := by have := hb; unfold rd at this; exact_mod_cast this
  have r (l) (hl : l < 6) := (abs_le.mp (rnd h hl (UL_val hl hn))).2
  have r0 := r 0 (by norm_num); have r1 := r 1 (by norm_num); have r2 := r 2 (by norm_num); have r3 := r 3 (by norm_num); have r4 := r 4 (by norm_num); have r5 := r 5 (by norm_num)
  have g : (at' gam 0 : ℝ) + at' gam 1 + at' gam 2 + at' gam 3 + at' gam 4 + at' gam 5 = 74 := by exact_mod_cast gam_sum
  have e : ((ls UL x n : ℤ) : ℝ) = (2^34 - (x 0 : ℝ)) * tb UL 0 n + (2^34 - (x 1 : ℝ)) * tb UL 1 n + (2^34 - (x 2 : ℝ)) * tb UL 2 n + (2^34 - (x 3 : ℝ)) * tb UL 3 n + (2^34 - (x 4 : ℝ)) * tb UL 4 n + (2^34 - (x 5 : ℝ)) * tb UL 5 n := by
    unfold ls; push_cast; ring
  rw [e]; unfold gf
  linarith
/-- the midpoint difference -/
theorem mid_val {x : ℕ → ℕ} (h : Gam x) {n : ℕ} (hn : n ∈ ivs) :
    2^61 * ((gf x (xn n) + gf x (xn (n+1)))/2 - gf x ((xn n + xn (n+1))/2)) ≤ (at' D0 n : ℝ) + ls DL x n := by
  have hn' := ivs_mem.mp hn
  have s1 := (s_lo (show n < 26 by omega)).2
  have s2 := (s_lo (show n + 1 < 26 by omega)).2
  have s3 := s_mid hn
  have hb := base; simp only [Bool.and_eq_true] at hb
  have b := of_decide_eq_true (List.all_eq_true.mp hb.2 n hn)
  have b' : (at' gu n : ℝ) + at' gu (n+1) - 2 * at' gm n + 2^15 * (74 * 2^27 + 1) ≤ at' D0 n * 2^15 := by unfold rd at b; exact_mod_cast b
  have r (l) (hl : l < 6) := (abs_le.mp (rnd h hl (DL_val hl hn))).1
  have r0 := r 0 (by norm_num); have r1 := r 1 (by norm_num); have r2 := r 2 (by norm_num); have r3 := r 3 (by norm_num); have r4 := r 4 (by norm_num); have r5 := r 5 (by norm_num)
  have g : (at' gam 0 : ℝ) + at' gam 1 + at' gam 2 + at' gam 3 + at' gam 4 + at' gam 5 = 74 := by exact_mod_cast gam_sum
  have e : ((ls DL x n : ℤ) : ℝ) = (2^34 - (x 0 : ℝ)) * tb DL 0 n + (2^34 - (x 1 : ℝ)) * tb DL 1 n + (2^34 - (x 2 : ℝ)) * tb DL 2 n + (2^34 - (x 3 : ℝ)) * tb DL 3 n + (2^34 - (x 4 : ℝ)) * tb DL 4 n + (2^34 - (x 5 : ℝ)) * tb DL 5 n := by
    unfold ls; push_cast; ring
  rw [e]; unfold gf
  linarith

set_option exponentiation.threshold 2000 in
/-- the error term is covered by the table `sig` -/
theorem err_val {n : ℕ} (hn : n ∈ ivs) :
    2^75 * ((641501 / 80000000 * (960 * sf (xn (n+1))^7) + (at' gam 0 / 64 * (641501 / 80000000 * ((M3 n 0 : ℝ) / (16 * 10000^3))) + at' gam 1 / 64 * (641501 / 80000000 * ((M3 n 1 : ℝ) / (16 * 10000^3))) +
      at' gam 2 / 64 * (641501 / 80000000 * ((M3 n 2 : ℝ) / (16 * 10000^3))) + at' gam 3 / 64 * (641501 / 80000000 * ((M3 n 3 : ℝ) / (16 * 10000^3))) +
      at' gam 4 / 64 * (641501 / 80000000 * ((M3 n 4 : ℝ) / (16 * 10000^3))) + at' gam 5 / 64 * (641501 / 80000000 * ((M3 n 5 : ℝ) / (16 * 10000^3))))) * (xn (n+1) - xn n)^3) ≤ at' sig n := by
  have hn' := ivs_mem.mp hn
  have s2 := (s_lo (show n + 1 < 26 by omega)).2
  have s0 : 0 ≤ 2^75 * sf (xn (n+1)) := by unfold sf; positivity
  have m := pow_le_pow_left₀ s0 s2 7
  have X := X_mono n hn
  have L : 0 ≤ (at' T24.One.X (n+1) : ℝ) - at' T24.One.X n := by have : (at' T24.One.X n : ℝ) < at' T24.One.X (n+1) := by exact_mod_cast X.2.1
                                                                 linarith
  have h := of_decide_eq_true (List.all_eq_true.mp rest n hn)
  have f : (List.range 6).foldl (fun s l => s + at' gam l * (if l < 2 then 0 else bd (d3 (P16.getD l [])) (at' T24.One.X n) (at' T24.One.X (n+1)) * 10000^(5-l))) 0
      = at' gam 0 * M3 n 0 + at' gam 1 * M3 n 1 + at' gam 2 * M3 n 2 + at' gam 3 * M3 n 3 + at' gam 4 * M3 n 4 + at' gam 5 * M3 n 5 := by
    simp only [show List.range 6 = [0,1,2,3,4,5] from rfl, List.foldl_cons, List.foldl_nil, M3, zero_add]
  rw [f] at h
  have h' : (641501:ℝ) * (at' T24.One.X (n+1) - at' T24.One.X n)^3 * (960 * (at' gu (n+1) : ℝ)^7 * 1024 * 10000^3 + 2^525 * (at' gam 0 * M3 n 0 + at' gam 1 * M3 n 1 + at' gam 2 * M3 n 2 + at' gam 3 * M3 n 3 + at' gam 4 * M3 n 4 + at' gam 5 * M3 n 5))
      ≤ at' sig n * (2^450 * 10^7 * 8 * 10000^3 * 1024 * 10000^3) := by exact_mod_cast h
  have k := mul_le_mul_of_nonneg_left m (show 0 ≤ (641501:ℝ) * (at' T24.One.X (n+1) - at' T24.One.X n)^3 * (960 * 1024 * 10000^3) by positivity)
  have e : xn (n+1) - xn n = (at' T24.One.X (n+1) - at' T24.One.X n) / 10000 := by unfold xn; ring
  rw [e]
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^450 * 10^7 * 8 * 10000^3 * 1024 * 10000^3 by positivity)
  refine le_trans (le_of_eq ?_) ((add_le_add_left k ((641501:ℝ) * (at' T24.One.X (n+1) - at' T24.One.X n)^3 * (2^525 * (at' gam 0 * M3 n 0 + at' gam 1 * M3 n 1 + at' gam 2 * M3 n 2 + at' gam 3 * M3 n 3 + at' gam 4 * M3 n 4 + at' gam 5 * M3 n 5)))).trans (le_trans (le_of_eq ?_) h'))
  · ring
  · ring

/-- **the one-variable part** -/
theorem one_var {x : ℕ → ℕ} (h : Gam x) {n : ℕ} (hn : n ∈ ivs) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    (1 - w) * ((at' U0 n : ℝ) + ls UL x n) + w * ((at' U0 (n+1) : ℝ) + ls UL x (n+1)) + 1 ≤
      2^55 * gf x ((1 - w) * xn n + w * xn (n+1)) + 4 * (w * (1 - w)) * (((at' D0 n : ℝ) + ls DL x n) / 2^6) := by
  have hn' := ivs_mem.mp hn
  have hb := base; simp only [Bool.and_eq_true] at hb
  have b1 := rg_iff.mp hb.1 n (by omega)
  have b2 := rg_iff.mp hb.1 (n+1) (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.add_sub_cancel] at b1 b2
  have v1 := node_val h (m := n) (by omega : n < 26) (b1.1.resolve_left (by omega))
  have v2 := node_val h (m := n) (by omega : n + 1 < 26) (b2.2.resolve_left (by omega))
  have md := mid_val h hn
  have X := X_mono n hn
  have ab : xn n < xn (n+1) := by unfold xn; have : (at' T24.One.X n : ℝ) < at' T24.One.X (n+1) := by exact_mod_cast X.2.1
                                  linarith
  have b1' : xn (n+1) < 1 := by unfold xn; have : (at' T24.One.X (n+1) : ℝ) ≤ 8110 := by exact_mod_cast X.2.2
                                linarith
  have P (l) (hl : l < 6) : Er (fun t => al x l * Lp l t) (xn n) (xn (n+1)) (at' gam l / 64 * (641501 / 80000000 * ((M3 n l : ℝ) / (16 * 10000^3)))) := by
    have p1 := Er_Lp hn hl 1 (by norm_num); have p2 := Er_Lp hn hl (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at p1 p2
    have q := p1.smul p2 (al x l)
    have C0 : 0 ≤ (641501 / 80000000 * ((M3 n l : ℝ) / (16 * 10000^3))) * (xn (n+1) - xn n)^3 := by
      have a := p1 (1/2) (by norm_num) (by norm_num)
      have a2 : (1 - (1:ℝ)/2) * xn n + 1/2 * xn (n+1) = (xn n + xn (n+1))/2 := by ring
      rw [a2] at a; linarith
    intro w h0 h1
    have t := q w h0 h1
    have m := mul_le_mul_of_nonneg_right (al_le h hl) C0
    linarith
  have E := (Er_sf ab b1').add (((((P 0 (by norm_num)).add (P 1 (by norm_num))).add (P 2 (by norm_num))).add (P 3 (by norm_num))).add (P 4 (by norm_num)) |>.add (P 5 (by norm_num)))
  have t := E w h0 h1
  have er := err_val hn
  change (1 - w) * gf x (xn n) + w * gf x (xn (n+1)) - gf x ((1 - w) * xn n + w * xn (n+1)) ≤ 4 * (w * (1 - w)) * ((gf x (xn n) + gf x (xn (n+1)))/2 - gf x ((xn n + xn (n+1))/2)) + _ at t
  have m1 := mul_le_mul_of_nonneg_left v1 (sub_nonneg.mpr h1)
  have m2 := mul_le_mul_of_nonneg_left v2 h0
  have m3 := mul_le_mul_of_nonneg_left md (show 0 ≤ 4 * (w * (1 - w)) by have := mul_nonneg h0 (sub_nonneg.mpr h1); linarith)
  linarith
end P24.Ang
