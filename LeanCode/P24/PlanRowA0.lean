import P24.TermArea
import P24.PlanRowADat

/-! # The area polynomial of the smaller diagonal: theory

`rowA` is at most half of the area on the domain `u v - d ≤ .905 / 2 (2 - u ^ 2 - v ^ 2)`.  As in `TermArea` the square of the area is at
least a quadratic polynomial of `k = D / C`, here `b k + c k ^ 2`, which touches at a point `z` that depends on the box.  Near the limit
of the domain a multiple `m G` of the slack `G ≥ 0` of the domain is subtracted, `m ≥ 0` a polynomial. -/

namespace P24.Area.RA
open P24.Plan CAP.Bernstein Finset

/-- the slack of the domain, 400 times -/
def gP : P3 := [[[362, 0, -181], [0, -400], [-181]], [[400]]]
/-- `(C rowA) ^ 2` -/
def sq : P3 := let cp := mul3 cP (toP3 rowA); mul3 cp cp
def unrow (P : Params) (Pp : ℕ) : ℕ → ℕ → Poly
  | 0, _ => []
  | k + 1, s => coef P Pp s :: unrow P Pp k (s + 1)
def unp2 (P : Params) (Pp N : ℕ) : ℕ → ℕ → P2
  | 0, _ => []
  | k + 1, s => unrow P Pp N s :: unp2 P Pp N k (s + N)
def unp3 (P : Params) (Pp N : ℕ) : ℕ → ℕ → P3
  | 0, _ => []
  | k + 1, s => unp2 P Pp N N s :: unp3 P Pp N k (s + N * N)
/-- the coefficients in the packed data -/
def unp (P : Params) (Pp : ℕ) : P3 := unp3 P Pp (P.n + 1) (P.n + 1) 0
/-- the polynomial of a box; `s` is `(C rowA) ^ 2` -/
def kQ (s : P3) (b c : ℤ) (m : List (ℤ × ℕ × ℕ × ℕ)) : P3 :=
  add3 (add3 (smul3 (2 ^ 80) (mul3 dP (add3 (smul3 b cP) (smul3 c dP)))) (smul3 (-(4 * qM)) s)) (smul3 (-2 ^ 70) (mul3 gP (toP3 m)))

noncomputable section
variable (P : Params) (Pp : ℕ) (u v w : ℝ)

theorem ev_unrow : ∀ k s, ev (unrow P Pp k s) u = ∑ e ∈ range k, (coef P Pp (s + e) : ℝ) * u ^ e
  | 0, s => by simp [unrow]
  | k + 1, s => by
    rw [unrow, ev_cons, ev_unrow k (s + 1), sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one, add_zero]
    congr 1
    exact sum_congr rfl fun e _ => by rw [show s + 1 + e = s + (e + 1) by ring]; ring
theorem ev_unp2 (N : ℕ) : ∀ k s, ev2 (unp2 P Pp N k s) u v = ∑ e ∈ range k, ev (unrow P Pp N (s + N * e)) u * v ^ e
  | 0, s => by simp [unp2, ev2]
  | k + 1, s => by
    rw [unp2, ev2, ev_unp2 N k (s + N), sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one, mul_zero, add_zero]
    congr 1
    exact sum_congr rfl fun e _ => by rw [show s + N + N * e = s + N * (e + 1) by ring]; ring
theorem ev_unp3 (N : ℕ) : ∀ k s, ev3 (unp3 P Pp N k s) u v w = ∑ e ∈ range k, ev2 (unp2 P Pp N N (s + N * N * e)) u v * w ^ e
  | 0, s => by simp [unp3, ev3]
  | k + 1, s => by
    rw [unp3, ev3, ev_unp3 N k (s + N * N), sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one, mul_zero, add_zero]
    congr 1
    exact sum_congr rfl fun e _ => by rw [show s + N * N + N * N * e = s + N * N * (e + 1) by ring]; ring
theorem ev_unp : ev3 (unp P Pp) u v w = pEval P Pp u v w := by
  rw [unp, ev_unp3, pEval]
  refine sum_congr rfl fun e3 _ => ?_
  rw [ev_unp2, sum_mul]
  refine sum_congr rfl fun e2 _ => ?_
  rw [ev_unrow, sum_mul, sum_mul]
  refine sum_congr rfl fun e1 _ => ?_
  rw [show 0 + (P.n + 1) * (P.n + 1) * e3 + (P.n + 1) * e2 + e1 = e1 + (P.n + 1) * (e2 + (P.n + 1) * e3) by ring]

theorem ev_g : ev3 gP u v w = 400 * (0.905 / 2 * (2 - u ^ 2 - v ^ 2) - (u * v - w)) := by simp [gP, ev3, ev2]; ring

/-- the square of the area is at least `b k + c k ^ 2` -/
theorem sq_low' {x k z b c : ℝ} (h0 : 0 ≤ x) (hp : x ≤ Real.pi) (hk : Real.cos x = 1 - k) (ka : 0 ≤ k) (kb : k ≤ 1 / 2) (z0 : 0 ≤ z)
    (hb : b ≤ 2 - 4 / 45 * z ^ 2 - 2 / 37 * z ^ 3) (hc : c ≤ 1 / 3 + 8 / 45 * z + 3 / 37 * z ^ 2) : b * k + c * k ^ 2 ≤ x ^ 2 := by
  have x1 : x ≤ Real.pi / 3 := by
    by_contra! g
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp g
    rw [Real.cos_pi_div_three] at this; linarith
  have x2 : x ≤ 1.05 := by linarith [Real.pi_lt_d2]
  have s1 : x ^ 2 ≤ 1.11 := by nlinarith
  have r := rem_nonneg (sq_nonneg x) s1
  have t := cos_low6 h0
  have k1 : k ≤ x ^ 2 / 2 - (x ^ 2) ^ 2 / 24 + (x ^ 2) ^ 3 / 720 := by
    rw [hk] at t; rw [← pow_mul, ← pow_mul]; norm_num; linarith
  have m : 2 * k + k ^ 2 / 3 + 4 / 45 * k ^ 3 + k ^ 4 / 37 ≤ x ^ 2 := by
    refine le_trans ?_ r
    gcongr
  have q1 : 0 ≤ k * (k - z) ^ 2 := mul_nonneg ka (sq_nonneg _)
  have q2 : 0 ≤ k * (k - z) ^ 2 * (k + 2 * z) := mul_nonneg q1 (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hb ka
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg k)
  nlinarith

theorem half_le {u v d p z : ℝ} {b c : ℤ} (q : 0 < 1 + u + v + d) (C : 0 < (1 + u) * (1 + v) * (1 + d))
    (lo : 0 ≤ 1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2)
    (hi : 0 ≤ (1 + u) * (1 + v) * (1 + d) - 2 * (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2))
    (z0 : 0 ≤ z) (hb : (b : ℝ) ≤ qM * (2 - 4 / 45 * z ^ 2 - 2 / 37 * z ^ 3)) (hc : (c : ℝ) ≤ qM * (1 / 3 + 8 / 45 * z + 3 / 37 * z ^ 2))
    (h : 0 < (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2) * (b * ((1 + u) * (1 + v) * (1 + d)) + c * (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2)) -
      4 * qM * ((1 + u) * (1 + v) * (1 + d) * p) ^ 2) : p ≤ Om u v d / 2 := by
  have co := cos_Om lo q C
  have x0 : 0 ≤ Om u v d := by
    unfold Om; have := Real.arctan_nonneg.mpr (show 0 ≤ Real.sqrt (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2) / (1 + u + v + d) by positivity)
    linarith
  have x1 : Om u v d ≤ Real.pi := by
    unfold Om; linarith [Real.arctan_lt_pi_div_two (Real.sqrt (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2) / (1 + u + v + d))]
  generalize Om u v d = x at *
  generalize (1 + u) * (1 + v) * (1 + d) = c' at *
  generalize 1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2 = d' at *
  have M : (0:ℝ) < qM := by unfold qM; norm_num
  have s := sq_low' (b := b / qM) (c := c / qM) x0 x1 co (by positivity) (by rw [div_le_iff₀ C]; linarith) z0
    (by rw [div_le_iff₀ M]; linarith) (by rw [div_le_iff₀ M]; linarith)
  have s' : d' * (b * c' + c * d') ≤ qM * (c' * x) ^ 2 := by
    have := mul_le_mul_of_nonneg_right s (show 0 ≤ (qM : ℝ) * c' ^ 2 by positivity)
    have e : ((b / qM : ℝ) * (d' / c') + c / qM * (d' / c') ^ 2) * (qM * c' ^ 2) = d' * (b * c' + c * d') := by field_simp
    rw [e] at this; linarith
  have t : (c' * (2 * p)) ^ 2 < (c' * x) ^ 2 := lt_of_mul_lt_mul_left (by nlinarith) M.le
  have t2 := abs_lt_of_sq_lt_sq t (by positivity)
  have := lt_of_mul_lt_mul_left ((abs_lt.mp t2).2) C.le
  linarith

/-- the domain -/
theorem dom {u v d : ℝ} (u0 : 0.6 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.6 ≤ v) (v1 : v ≤ 0.811) (d0 : -0.2049 ≤ d) (d1 : d ≤ 0.521)
    (g : u * v - d ≤ 0.905 / 2 * (2 - u ^ 2 - v ^ 2)) : 0 < 1 + u + v + d ∧ 0 < (1 + u) * (1 + v) * (1 + d) ∧
      0 ≤ 1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2 ∧
      0 ≤ (1 + u) * (1 + v) * (1 + d) - 2 * (1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2) := by
  have pu : 0 < 1 + u := by linarith
  have pv : 0 < 1 + v := by linarith
  have pd : 0 < 1 + d := by linarith
  have a0 : 0.342 ≤ 1 - u ^ 2 := by nlinarith
  have a1 : 1 - u ^ 2 ≤ 0.64 := by nlinarith
  have b0 : 0.342 ≤ 1 - v ^ 2 := by nlinarith
  have b1 : 1 - v ^ 2 ≤ 0.64 := by nlinarith
  have uv : 0.36 ≤ u * v := by nlinarith
  have e : 1 + 2 * u * v * d - u ^ 2 - v ^ 2 - d ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) - (u * v - d) ^ 2 := by ring
  have g' : u * v - d ≤ 0.4525 * ((1 - u ^ 2) + (1 - v ^ 2)) := by linarith
  have g2 : -0.161 ≤ u * v - d := by linarith
  refine ⟨by linarith, by positivity, ?_, ?_⟩
  · rw [e]
    generalize 1 - u ^ 2 = a at *
    generalize 1 - v ^ 2 = b at *
    generalize u * v - d = t at *
    have h1 : t ^ 2 ≤ (0.4525 * (a + b)) ^ 2 := by
      apply sq_le_sq'
      · nlinarith
      · exact g'
    have h2 : 0 ≤ (2.4 * a - b) * (2.4 * b - a) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [e]
    have h1 : (1 - u ^ 2) * (1 - v ^ 2) ≤ 0.64 * 0.64 := mul_le_mul a1 b1 (by linarith) (by norm_num)
    have h2 : 1.6 * 1.6 ≤ (1 + u) * (1 + v) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h3 : 1.6 * 1.6 * 0.795 ≤ (1 + u) * (1 + v) * (1 + d) := mul_le_mul h2 (by linarith) (by norm_num) (by positivity)
    nlinarith [sq_nonneg (u * v - d)]

theorem ev_kQ {s : P3} (hs : ev3 s u v w = ((1 + u) * (1 + v) * (1 + w) * polR rowA u v w) ^ 2) (b c : ℤ) (m : List (ℤ × ℕ × ℕ × ℕ)) :
    ev3 (kQ s b c m) u v w = 2 ^ 80 * ((1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) *
        (b * ((1 + u) * (1 + v) * (1 + w)) + c * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2)) -
        4 * qM * ((1 + u) * (1 + v) * (1 + w) * (polR rowA u v w / 2 ^ 40)) ^ 2) -
      2 ^ 70 * (400 * (0.905 / 2 * (2 - u ^ 2 - v ^ 2) - (u * v - w)) * polR m u v w) := by
  simp only [kQ, ev3_add, ev3_smul, ev3_mul, ev3_toP3, ev_c, ev_d, ev_g, hs]; push_cast; ring

theorem ev_sq {PS : Params} {DS : ℕ} (h : agree3 PS DS sq = true) :
    ev3 (unp PS DS) u v w = ((1 + u) * (1 + v) * (1 + w) * polR rowA u v w) ^ 2 := by
  rw [ev_unp, agree3_sound u v w h, sq]; simp only [ev3_mul, ev3_toP3, ev_c]; ring

theorem good {u v d z : ℝ} {b c : ℤ} {m : List (ℤ × ℕ × ℕ × ℕ)} {PS : Params} {DS : ℕ} (hS : agree3 PS DS sq = true)
    (u0 : 0.6 ≤ u) (u1 : u ≤ 0.811) (v0 : 0.6 ≤ v) (v1 : v ≤ 0.811) (d0 : -0.2049 ≤ d) (d1 : d ≤ 0.521)
    (g : u * v - d ≤ 0.905 / 2 * (2 - u ^ 2 - v ^ 2)) (z0 : 0 ≤ z)
    (hb : (b : ℝ) ≤ qM * (2 - 4 / 45 * z ^ 2 - 2 / 37 * z ^ 3)) (hc : (c : ℝ) ≤ qM * (1 / 3 + 8 / 45 * z + 3 / 37 * z ^ 2))
    (hm : 0 ≤ polR m u v d) (h : 0 < ev3 (kQ (unp PS DS) b c m) u v d) : polR rowA u v d ≤ 2 ^ 40 * (Om u v d / 2) := by
  obtain ⟨q, C, lo, hi⟩ := dom u0 u1 v0 v1 d0 d1 g
  rw [ev_kQ u v d (ev_sq u v d hS)] at h
  have g0 := mul_nonneg (sub_nonneg.mpr g) hm
  have := half_le (p := polR rowA u v d / 2 ^ 40) q C lo hi z0 hb hc (by linarith)
  rw [div_le_iff₀ (by positivity)] at this; linarith

theorem polR_nil : polR [] u v w = 0 := by simp [polR]
end
end P24.Area.RA
