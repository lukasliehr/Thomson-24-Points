import P24.AngGramFin
import P24.AngIv
import T24.Rows

/-! # Pairs that are not edges, first part: one piece of the table

On a piece the polynomial with the stored Bernstein coefficients is at most `(2 - 2 t)^(-1/2)`; with the rounded coefficients of the
polynomials `-2 P_l` the smallest of the seven rows bounds the pair function from below. -/
namespace P24.Ang
open T24.Rows Finset P24.Curv
open T24.One (at')

theorem sum_rg (n : ℕ) (f : ℕ → ℤ) : T24.Rows.sum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem nth_getD {α : Type} (d : α) (l : List α) (i : ℕ) : nth d l i = l.getD i d := by
  unfold nth
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => simp
theorem bin_ch : ∀ n < 7, ∀ k < 7, bin n k = n.choose k := by decide

/-- the basis functions, `x + y = 1` -/
def bb (h : ℕ) (x y : ℝ) : ℝ := (Nat.choose 6 h : ℝ) * (x^h * y^(6-h))
theorem bb_nonneg (h : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ bb h x y := by unfold bb; positivity
theorem bb_sum {x y : ℝ} (h : x + y = 1) : ∑ i ∈ range 7, bb i x y = 1 := by
  have : ∑ i ∈ range 7, bb i x y = (x + y)^6 := by
    simp only [sum_range_succ, sum_range_zero, bb, Nat.choose]; push_cast; ring
  rw [this, h, one_pow]

/-- a power in the basis -/
theorem bern_pow {x y : ℝ} (h1 : x + y = 1) (a b : ℤ) {k : ℕ} (hk : k < 7) :
    ∑ h ∈ range 7, bb h x y * ((nth 0 hom k * T24.Rows.sum (k+1) (fun j => (bin h j * bin (6-h) (k-j) : ℕ) * a^(k-j) * b^j) : ℤ) : ℝ)
      = 60*10^24 * ((y * a + x * b) / 10^4)^k := by
  have e : ∑ h ∈ range 7, bb h x y * ((nth 0 hom k * T24.Rows.sum (k+1) (fun j => (bin h j * bin (6-h) (k-j) : ℕ) * a^(k-j) * b^j) : ℤ) : ℝ)
      = ∑ h ∈ range 7, bb h x y * (((hom.getD k 0 : ℤ) : ℝ) * ∑ j ∈ range (k+1), ((h.choose j * (6-h).choose (k-j) : ℕ) : ℝ) * (a:ℝ)^(k-j) * (b:ℝ)^j) := by
    refine sum_congr rfl fun h hh => ?_
    rw [nth_getD, sum_rg, Int.cast_mul, Int.cast_sum]
    refine congrArg _ (congrArg _ (sum_congr rfl fun j hj => ?_))
    have := mem_range.mp hh; have := mem_range.mp hj
    rw [bin_ch h (by omega) j (by omega), bin_ch (6-h) (by omega) (k-j) (by omega)]
    push_cast; ring
  rw [e]
  have key : ∑ h ∈ range 7, bb h x y * (((hom.getD k 0 : ℤ) : ℝ) * ∑ j ∈ range (k+1), ((h.choose j * (6-h).choose (k-j) : ℕ) : ℝ) * (a:ℝ)^(k-j) * (b:ℝ)^j)
      = 60*10^24 * ((y * a + x * b) / 10^4)^k * (x + y)^(6-k) := by
    interval_cases k <;> simp only [sum_range_succ, sum_range_zero, bb, Nat.choose, hom, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub, Nat.reduceAdd] <;> push_cast <;> ring
  rw [key, h1, one_pow, mul_one]

theorem bern_sum {x y : ℝ} (h1 : x + y = 1) (a b : ℤ) (p : List ℤ) (hp : p.length ≤ 7) :
    ∑ h ∈ range 7, bb h x y * (bern p a b h : ℝ) = 60*10^24 * ∑ k ∈ range p.length, (at' p k : ℝ) * ((y * a + x * b) / 10^4)^k := by
  have e (h : ℕ) : (bern p a b h : ℝ) = ∑ k ∈ range p.length, (at' p k : ℝ) *
      ((nth 0 hom k * T24.Rows.sum (k+1) (fun j => (bin h j * bin (6-h) (k-j) : ℕ) * a^(k-j) * b^j) : ℤ) : ℝ) := by
    unfold bern; rw [sum_rg, Int.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [nth_getD, mul_assoc, Int.cast_mul]; rfl
  simp only [e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have := bern_pow h1 a b (k := k) (by have := mem_range.mp hk; omega)
  rw [show 60*10^24 * ((at' p k : ℝ) * ((y * a + x * b) / 10^4)^k) = (at' p k : ℝ) * (60*10^24 * ((y * a + x * b) / 10^4)^k) by ring, ← this, mul_sum]
  exact sum_congr rfl fun h _ => by ring

theorem leg_P16 : ∀ l < 6, nth [] leg (l+1) = T24.One.P16.getD l [] ∧ (T24.One.P16.getD l []).length ≤ 7 := by decide

/-- the polynomial `-2 P_l` with rounded coefficients -/
theorem qr_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + y = 1) (a b : ℤ) {l : ℕ} (hl : l < 6) :
    |∑ h ∈ range 7, bb h x y * ((qr (l+1) h a b : ℝ) / 2^24) + 2 * Lp l ((y * a + x * b) / 10^4)| ≤ 1 / 2^25 := by
  obtain ⟨e1, e2⟩ := leg_P16 l hl
  have s := bern_sum h1 a b _ e2
  have L : Lp l ((y * a + x * b) / 10^4) = (∑ h ∈ range 7, bb h x y * (bern (T24.One.P16.getD l []) a b h : ℝ)) / (960*10^24) := by
    rw [s]; unfold Lp; rw [pe_sum']; ring
  have r (h : ℕ) : |(qr (l+1) h a b : ℝ) / 2^24 + 2 * ((bern (T24.One.P16.getD l []) a b h : ℝ) / (960*10^24))| ≤ 1 / 2^25 := by
    unfold qr; rw [e1]
    set N : ℤ := bern (T24.One.P16.getD l []) a b h
    have d1 := Int.mul_ediv_add_emod (-4 * 2^24 * N + 960*10^24) (2*(960*10^24))
    have d2 := Int.emod_nonneg (-4 * 2^24 * N + 960*10^24) (show (2*(960*10^24) : ℤ) ≠ 0 by norm_num)
    have d3 := Int.emod_lt_of_pos (-4 * 2^24 * N + 960*10^24) (show (0:ℤ) < 2*(960*10^24) by norm_num)
    generalize (-4 * 2^24 * N + 960*10^24) / (2*(960*10^24)) = q at *
    generalize (-4 * 2^24 * N + 960*10^24) % (2*(960*10^24)) = m at *
    have d1' : (2*(960*10^24)) * (q:ℝ) + m = -4 * 2^24 * N + 960*10^24 := by exact_mod_cast d1
    have d2' : (0:ℝ) ≤ m := by exact_mod_cast d2
    have d3' : (m:ℝ) < 2*(960*10^24) := by exact_mod_cast d3
    rw [abs_le]; constructor <;> linarith
  have f : ∑ h ∈ range 7, bb h x y * ((qr (l+1) h a b : ℝ) / 2^24) + 2 * ((∑ h ∈ range 7, bb h x y * (bern (T24.One.P16.getD l []) a b h : ℝ)) / (960*10^24)) =
      ∑ h ∈ range 7, bb h x y * ((qr (l+1) h a b : ℝ) / 2^24 + 2 * ((bern (T24.One.P16.getD l []) a b h : ℝ) / (960*10^24))) := by
    rw [sum_div, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun h _ => by ring
  rw [L, f]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have g := sum_le_sum fun h (_ : h ∈ range 7) => mul_le_mul_of_nonneg_left (r h) (bb_nonneg h hx hy)
  rw [← sum_mul, bb_sum h1, one_mul] at g
  refine le_trans (le_of_eq (sum_congr rfl fun h _ => ?_)) g
  rw [abs_mul, abs_of_nonneg (bb_nonneg h hx hy)]

/-- the coefficients of the square -/
def sq7 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : List ℕ := [c0*c0, 12*(c0*c1), 30*(c0*c2)+36*(c1*c1), 40*(c0*c3)+180*(c1*c2), 30*(c0*c4)+240*(c1*c3)+225*(c2*c2),
  12*(c0*c5)+180*(c1*c4)+600*(c2*c3), 2*(c0*c6)+72*(c1*c5)+450*(c2*c4)+400*(c3*c3), 12*(c1*c6)+180*(c2*c5)+600*(c3*c4), 30*(c2*c6)+240*(c3*c5)+225*(c4*c4),
  40*(c3*c6)+180*(c4*c5), 30*(c4*c6)+36*(c5*c5), 12*(c5*c6), c6*c6]
def b13 : List ℕ := [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1]
/-- the coefficients of the square times `2 - 2 t` are at most one -/
def sOK (s : List ℕ) (a b : ℤ) : Bool := (List.range 14).all fun k =>
  decide (((s.getD k 0 : ℕ) : ℤ) * (20000 - 2*a) + (if k = 0 then 0 else ((s.getD (k-1) 0 : ℕ) : ℤ) * (20000 - 2*b)) ≤ 10^4 * 4^46 * (b13.getD k 0 : ℕ))
def pOK (p : Piece) : Bool := decide (p.b < 10000) && decide (p.a < p.b) && match p.c with
  | [c0, c1, c2, c3, c4, c5, c6] => sOK (sq7 c0 c1 c2 c3 c4 c5 c6) p.a p.b
  | _ => false
theorem pieces_ok : pieces3.all pOK = true := by decide +kernel

theorem sq_shift (f : ℕ → ℝ) (z : f 13 = 0) (x y U V : ℝ) : (∑ k ∈ range 13, f k * (x^k * y^(12-k))) * (y * U + x * V) =
    ∑ k ∈ range 14, (f k * U + (if k = 0 then 0 else f (k-1) * V)) * (x^k * y^(13-k)) := by
  simp only [sum_range_succ, sum_range_zero, z, Nat.reduceSub, if_true, if_false, OfNat.ofNat_ne_zero, one_ne_zero]; ring

theorem sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + y = 1) {s : List ℕ} (hs : s.length = 13) {a b : ℤ} (h : sOK s a b = true) :
    (∑ k ∈ range 13, ((s.getD k 0 : ℕ) : ℝ) * (x^k * y^(12-k))) * (y * (20000 - 2*a) + x * (20000 - 2*b)) ≤ 10^4 * 4^46 := by
  have r (k : ℕ) (hk : k < 14) : (((s.getD k 0 : ℕ) : ℝ) * (20000 - 2*a) + (if k = 0 then 0 else ((s.getD (k-1) 0 : ℕ) : ℝ) * (20000 - 2*b))) * (x^k * y^(13-k)) ≤
      10^4 * 4^46 * (b13.getD k 0 : ℕ) * (x^k * y^(13-k)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))
    split_ifs at this ⊢
    · exact_mod_cast this
    · exact_mod_cast this
  have t := sum_le_sum fun k (hk : k ∈ range 14) => r k (mem_range.mp hk)
  have z : s.getD 13 0 = 0 := List.getD_eq_default _ _ hs.le

  have u : ∑ k ∈ range 14, 10^4 * 4^46 * ((b13.getD k 0 : ℕ) : ℝ) * (x^k * y^(13-k)) = 10^4 * 4^46 * (x + y)^13 := by
    simp only [sum_range_succ, sum_range_zero, b13, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub]; push_cast; ring
  rw [u, h1, one_pow, mul_one] at t
  refine le_trans (le_of_eq ?_) t
  exact sq_shift (fun k => ((s.getD k 0 : ℕ) : ℝ)) (by simp only [z, Nat.cast_zero]) x y _ _

theorem p_sq (c0 c1 c2 c3 c4 c5 c6 : ℕ) (x y : ℝ) : (∑ h ∈ range 7, bb h x y * (([c0, c1, c2, c3, c4, c5, c6].getD h 0 : ℕ) : ℝ))^2 =
    ∑ k ∈ range 13, (((sq7 c0 c1 c2 c3 c4 c5 c6).getD k 0 : ℕ) : ℝ) * (x^k * y^(12-k)) := by
  simp only [sum_range_succ, sum_range_zero, sq7, bb, Nat.choose, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub, Nat.reduceAdd]; push_cast; ring

/-- the stored polynomial is below `(2 - 2 t)^(-1/2)` -/
theorem piece_below {p : Piece} (h : pOK p = true) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + y = 1) :
    (∑ h ∈ range 7, bb h x y * ((p.c.getD h 0 : ℕ) : ℝ)) / 2^46 ≤ 2 * sf ((y * p.a + x * p.b) / 10^4) := by
  obtain ⟨g, a, b, c⟩ := p
  unfold pOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hab⟩, hc⟩ := h
  split at hc
  · rename_i c0 c1 c2 c3 c4 c5 c6
    have k := sq_le hx hy h1 rfl hc
    rw [← p_sq] at k
    show (∑ h ∈ range 7, bb h x y * (([c0, c1, c2, c3, c4, c5, c6].getD h 0 : ℕ) : ℝ)) / 2^46 ≤ 2 * sf ((y * a + x * b) / 10^4)
    have S0 : 0 ≤ ∑ h ∈ range 7, bb h x y * (([c0, c1, c2, c3, c4, c5, c6].getD h 0 : ℕ) : ℝ) := sum_nonneg fun h _ => mul_nonneg (bb_nonneg h hx hy) (Nat.cast_nonneg _)
    generalize ∑ h ∈ range 7, bb h x y * (([c0, c1, c2, c3, c4, c5, c6].getD h 0 : ℕ) : ℝ) = S at k S0 ⊢
    have hb' : (b:ℝ) < 10000 := by exact_mod_cast hb
    have ha' : (a:ℝ) < 10000 := lt_trans (by exact_mod_cast hab) hb'
    have e : y * (20000 - 2*(a:ℝ)) + x * (20000 - 2*b) = 10^4 * (2 - 2 * ((y * a + x * b) / 10^4)) := by
      rw [show y * (20000 - 2*(a:ℝ)) + x * (20000 - 2*b) = 20000 * (x + y) - 2 * (y * a + x * b) by ring, h1]; ring
    have T : 0 < 2 - 2 * ((y * a + x * b) / 10^4) := by
      have : 0 < y * (20000 - 2*(a:ℝ)) + x * (20000 - 2*b) := by
        rcases hx.eq_or_lt with r | r
        · subst r; have : y = 1 := by linarith
          subst this; linarith
        · have := mul_pos r (show 0 < 20000 - 2 * (b:ℝ) by linarith)
          have := mul_nonneg hy (show 0 ≤ 20000 - 2 * (a:ℝ) by linarith)
          linarith
      rw [e] at this; linarith
    rw [e] at k
    have f : 2 * sf ((y * a + x * b) / 10^4) = (√(2 - 2 * ((y * a + x * b) / 10^4)))⁻¹ := by unfold sf; rw [one_div, mul_inv]; ring
    rw [f]
    generalize 2 - 2 * ((y * a + x * b) / 10^4) = w at T k ⊢
    have q := Real.sqrt_pos.mpr T
    rw [← one_div, le_div_iff₀ q]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt T.le, div_pow, one_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    have : (4:ℝ)^46 = (2^46)^2 := by norm_num
    rw [this] at k
    linarith
  · exact absurd hc (by simp)

/-- **One piece.**  `W` is at most the seven rows; `a l` are the multipliers of `2 P_l`. -/
theorem piece_val {p : Piece} (h : pOK p = true) {t : ℝ} (ha : (p.a : ℝ) / 10^4 ≤ t) (hb : t ≤ (p.b : ℝ) / 10^4) (m : ℕ → ℝ) {W : ℝ}
    (hW : ∀ h < 7, W ≤ ((p.c.getD h 0 : ℕ) : ℝ) / 2^46 - ∑ l ∈ range 6, m l * ((qr (l+1) h p.a p.b : ℝ) / 2^24)) :
    W ≤ 2 * (sf t + ∑ l ∈ range 6, m l * Lp l t) + ∑ l ∈ range 6, |m l| / 2^25 := by
  have ab : (p.a : ℝ) < p.b := by
    unfold pOK at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact_mod_cast h.1.2
  obtain ⟨x, y, hx, hy, h1, e⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 1 ∧ (y * p.a + x * p.b) / 10^4 = t := by
    have d : (0:ℝ) < p.b - p.a := by linarith
    refine ⟨(10^4 * t - p.a) / (p.b - p.a), (p.b - 10^4 * t) / (p.b - p.a), div_nonneg (by linarith) d.le, div_nonneg (by linarith) d.le, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq d.ne']; ring
    · field_simp; ring
  have b := piece_below h hx hy h1
  rw [e] at b
  have s := sum_le_sum fun h (hh : h ∈ range 7) => mul_le_mul_of_nonneg_left (hW h (mem_range.mp hh)) (bb_nonneg h hx hy)
  rw [← sum_mul, bb_sum h1, one_mul] at s
  have f : ∑ h ∈ range 7, bb h x y * (((p.c.getD h 0 : ℕ) : ℝ) / 2^46 - ∑ l ∈ range 6, m l * ((qr (l+1) h p.a p.b : ℝ) / 2^24)) =
      (∑ h ∈ range 7, bb h x y * ((p.c.getD h 0 : ℕ) : ℝ)) / 2^46 - ∑ l ∈ range 6, m l * ∑ h ∈ range 7, bb h x y * ((qr (l+1) h p.a p.b : ℝ) / 2^24) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum, sum_div]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun h _ => by ring
    · exact sum_congr rfl fun h _ => sum_congr rfl fun l _ => by ring
  rw [f] at s
  have r : ∑ l ∈ range 6, -(m l * ∑ h ∈ range 7, bb h x y * ((qr (l+1) h p.a p.b : ℝ) / 2^24)) ≤ ∑ l ∈ range 6, (2 * (m l * Lp l t) + |m l| / 2^25) := by
    refine sum_le_sum fun l hl => ?_
    have q := qr_sum hx hy h1 p.a p.b (mem_range.mp hl)
    rw [e] at q
    generalize ∑ h ∈ range 7, bb h x y * ((qr (l+1) h p.a p.b : ℝ) / 2^24) = Q at q ⊢
    have k := mul_le_mul_of_nonneg_left q (abs_nonneg (m l))
    rw [← abs_mul] at k
    have := neg_abs_le (m l * (Q + 2 * Lp l t))
    linarith
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum] at r
  linarith
end P24.Ang
