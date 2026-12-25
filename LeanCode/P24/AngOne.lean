import P24.AngDig
import P24.CurvPoly
import T24.NodeOne

/-! # The one-variable part of a face function on an interval between two nodes -/
namespace P24.Ang
open T24.One

/-- `s(u) = f(u)/2` -/
noncomputable def sf (u : ℝ) : ℝ := 1 / (2 * √(2 - 2*u))
/-- the node -/
noncomputable def xn (n : ℕ) : ℝ := (at' X n : ℝ) / 10000

theorem ivs_mem {n : ℕ} : n ∈ ivs ↔ (n < 25 ∧ n ≠ 7) := by
  constructor
  · intro h; have : ∀ n ∈ ivs, n < 25 ∧ n ≠ 7 := by decide
    exact this n h
  · rintro ⟨h, g⟩; have : ∀ n < 25, n ≠ 7 → n ∈ ivs := by decide
    exact this n h g
theorem X_mono : ∀ n ∈ ivs, 4112 ≤ at' X n ∧ at' X n < at' X (n+1) ∧ at' X (n+1) ≤ 8110 := by decide +kernel
theorem X_le : ∀ n < 26, 4112 ≤ at' X n ∧ at' X n ≤ 8110 := by decide +kernel

/-- `g_n ≤ 2^75 s(u_n) ≤ G_n` -/
theorem root_lo {g x : ℤ} (hx : x < 10000) (h0 : 0 ≤ g) (h : g * g * (8 * (10000 - x)) ≤ 2^150 * 10000) : (g:ℝ) ≤ 2^75 * sf ((x:ℝ)/10000) := by
  have x1 : 0 < 2 - 2*((x:ℝ)/10000) := by have : (x:ℝ) < 10000 := by exact_mod_cast hx
                                          linarith
  have r := Real.sqrt_pos.mpr x1
  have e := Real.sq_sqrt x1.le
  have h' : (g:ℝ) * g * (8 * (10000 - x)) ≤ 2^150 * 10000 := by exact_mod_cast h
  have g0 : (0:ℝ) ≤ g := by exact_mod_cast h0
  unfold sf
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, e]; linarith
theorem root_hi {g x : ℤ} (hx : x < 10000) (h0 : 0 ≤ g) (h : 2^150 * 10000 ≤ g * g * (8 * (10000 - x))) : 2^75 * sf ((x:ℝ)/10000) ≤ (g:ℝ) := by
  have x1 : 0 < 2 - 2*((x:ℝ)/10000) := by have : (x:ℝ) < 10000 := by exact_mod_cast hx
                                          linarith
  have r := Real.sqrt_pos.mpr x1
  have e := Real.sq_sqrt x1.le
  have h' : (2:ℝ)^150 * 10000 ≤ (g:ℝ) * g * (8 * (10000 - x)) := by exact_mod_cast h
  have g0 : (0:ℝ) ≤ g := by exact_mod_cast h0
  unfold sf
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, e]; linarith
theorem s_lo {n : ℕ} (hn : n < 26) : (at' gl n : ℝ) ≤ 2^75 * sf (xn n) ∧ 2^75 * sf (xn n) ≤ (at' gu n : ℝ) := by
  have h := roots; simp only [Bool.and_eq_true] at h
  have h1 := rg_iff.mp h.1 n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have x := (X_le n hn).2
  exact ⟨root_lo (by omega) h1.1.1.1 h1.1.1.2, root_hi (by omega) h1.1.2 h1.2⟩
theorem s_mid {n : ℕ} (hn : n ∈ ivs) : (at' gm n : ℝ) ≤ 2^75 * sf ((xn n + xn (n+1))/2) := by
  have h := roots; simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have x := X_mono n hn
  have x1 : 0 < 2 - 2*((xn n + xn (n+1))/2) := by
    unfold xn; have a : (at' X n : ℝ) < at' X (n+1) := by exact_mod_cast x.2.1
    have b : (at' X (n+1) : ℝ) ≤ 8110 := by exact_mod_cast x.2.2
    linarith
  have r := Real.sqrt_pos.mpr x1
  have e := Real.sq_sqrt x1.le
  have h' : (at' gm n:ℝ) * at' gm n * (4 * (20000 - at' X n - at' X (n+1))) ≤ 2^150 * 10000 := by
    have := h1.2; unfold T24.One.sq at this; exact_mod_cast this
  have g0 : (0:ℝ) ≤ at' gm n := by exact_mod_cast h1.1
  unfold sf
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, e]; unfold xn; linarith

/-! ### The interpolation error of a function with bounded third derivative -/
/-- the affine interpolant minus the function, at a point with weight `w`, against its value at the midpoint -/
def Er (f : ℝ → ℝ) (a b C : ℝ) : Prop := ∀ w, 0 ≤ w → w ≤ 1 →
  (1 - w) * f a + w * f b - f ((1 - w) * a + w * b) ≤ 4 * (w * (1 - w)) * ((f a + f b)/2 - f ((a + b)/2)) + C * (b - a)^3
theorem Er.add {f g : ℝ → ℝ} {a b C D : ℝ} (h : Er f a b C) (k : Er g a b D) : Er (fun t => f t + g t) a b (C + D) := by
  intro w h0 h1; have := h w h0 h1; have := k w h0 h1; linarith
theorem Er.smul {f : ℝ → ℝ} {a b C : ℝ} (h : Er f a b C) (g : Er (fun t => -f t) a b C) (k : ℝ) : Er (fun t => k * f t) a b (|k| * C) := by
  intro w h0 h1
  rcases le_total 0 k with q|q
  · rw [abs_of_nonneg q]; have := mul_le_mul_of_nonneg_left (h w h0 h1) q; linarith
  · rw [abs_of_nonpos q]; have := mul_le_mul_of_nonneg_left (g w h0 h1) (neg_nonneg.mpr q); linarith

theorem kappa (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : |w * (w - 1/2) * (w - 1)| ≤ 6 * (641501 / 80000000) := by
  have key (v : ℝ) (a : 0 ≤ v) (b : v ≤ 1/2) : (1/4 - v^2) * v ≤ 6 * (641501 / 80000000) := by
    nlinarith [mul_nonneg (sq_nonneg (v - 2886751/10000000)) (by linarith : 0 ≤ v + 2 * (2886751/10000000))]
  have e : w * (w - 1/2) * (w - 1) = -((1/4 - (w - 1/2)^2) * (w - 1/2)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ 1/4 - (w - 1/2)^2 by nlinarith)]
  have := key |w - 1/2| (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rwa [sq_abs] at this

/-- a function with four zeros has a zero of the third derivative -/
theorem rolle3 {f f1 f2 f3 : ℝ → ℝ} {a b p q r s : ℝ} (d1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f1 x) x) (d2 : ∀ x ∈ Set.Icc a b, HasDerivAt f1 (f2 x) x) (d3 : ∀ x ∈ Set.Icc a b, HasDerivAt f2 (f3 x) x)
    (ap : a ≤ p) (pq : p < q) (qr : q < r) (rs : r < s) (sb : s ≤ b) (e1 : f p = 0) (e2 : f q = 0) (e3 : f r = 0) (e4 : f s = 0) : ∃ x ∈ Set.Icc a b, f3 x = 0 := by
  have R {g g' : ℝ → ℝ} (d : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) {u v : ℝ} (au : a ≤ u) (uv : u < v) (vb : v ≤ b) (e : g u = g v) : ∃ x, u < x ∧ x < v ∧ g' x = 0 := by
    obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_zero uv (fun y hy => (d y ⟨au.trans hy.1, hy.2.trans vb⟩).continuousAt.continuousWithinAt) e
      (fun y hy => d y ⟨au.trans hy.1.le, hy.2.le.trans vb⟩)
    exact ⟨x, hx.1, hx.2, h⟩
  obtain ⟨x1, a1, b1, h1⟩ := R d1 ap pq (by linarith) (by rw [e1, e2])
  obtain ⟨x2, a2, b2, h2⟩ := R d1 (by linarith) qr (by linarith) (by rw [e2, e3])
  obtain ⟨x3, a3, b3, h3⟩ := R d1 (by linarith) rs sb (by rw [e3, e4])
  obtain ⟨y1, c1, k1, g1⟩ := R d2 (u := x1) (v := x2) (by linarith) (by linarith) (by linarith) (by rw [h1, h2])
  obtain ⟨y2, c2, k2, g2⟩ := R d2 (u := x2) (v := x3) (by linarith) (by linarith) (by linarith) (by rw [h2, h3])
  obtain ⟨z, m1, m2, h⟩ := R d3 (u := y1) (v := y2) (by linarith) (by linarith) (by linarith) (by rw [g1, g2])
  exact ⟨z, ⟨by linarith, by linarith⟩, h⟩

theorem Er.of {f f1 f2 f3 : ℝ → ℝ} {a b M : ℝ} (ab : a < b) (d1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f1 x) x) (d2 : ∀ x ∈ Set.Icc a b, HasDerivAt f1 (f2 x) x)
    (d3 : ∀ x ∈ Set.Icc a b, HasDerivAt f2 (f3 x) x) (hM : ∀ x ∈ Set.Icc a b, |f3 x| ≤ M) : Er f a b (641501 / 80000000 * M) := by
  intro w h0 h1
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, ab.le⟩)
  have L : 0 < b - a := by linarith
  have R0 : 0 ≤ 641501 / 80000000 * M * (b - a)^3 := by positivity
  rcases eq_or_lt_of_le h0 with rfl|w0
  · simp only [sub_zero, one_mul, zero_mul, add_zero, mul_zero, sub_self, zero_add]; linarith
  rcases eq_or_lt_of_le h1 with rfl|w1
  · simp only [sub_self, zero_mul, one_mul, zero_add, mul_zero]; linarith
  by_cases hw : w = 1/2
  · subst hw
    rw [show (1 - (1:ℝ)/2) * a + 1/2 * b = (a + b)/2 by ring]; linarith
  let c := (a + b)/2
  let u := (1 - w) * a + w * b
  let D := (f a + f b)/2 - f c
  -- the quadratic interpolant at `a, c, b` plus a cubic term
  let P : ℝ → ℝ := fun t => f a + (t - a)/(b - a) * (f b - f a) - 4 * ((t - a)/(b - a)) * (1 - (t - a)/(b - a)) * D
  let W : ℝ → ℝ := fun t => (t - a) * (t - c) * (t - b)
  have ua : u - a = w * (b - a) := by simp only [u]; ring
  have ub : u - b = (w - 1) * (b - a) := by simp only [u]; ring
  have uc : u - c = (w - 1/2) * (b - a) := by simp only [u, c]; ring
  have Wu : W u = w * (w - 1/2) * (w - 1) * (b - a)^3 := by simp only [W]; rw [ua, ub, uc]; ring
  have Wn : W u ≠ 0 := by
    rw [Wu]; refine mul_ne_zero (mul_ne_zero (mul_ne_zero w0.ne' (sub_ne_zero.mpr hw)) (by linarith)) (by positivity)
  let K := (f u - P u) / W u
  let g : ℝ → ℝ := fun t => f t - P t - K * W t
  have g_u : g u = 0 := by simp only [g, K]; rw [div_mul_cancel₀ _ Wn]; ring
  have g_a : g a = 0 := by simp [g, P, W]
  have g_b : g b = 0 := by simp only [g, P, W]; rw [div_self L.ne']; ring
  have g_c : g c = 0 := by
    have : (c - a)/(b - a) = 1/2 := by rw [div_eq_div_iff L.ne' two_ne_zero]; simp only [c]; ring
    simp only [g, P, W]; rw [this]; simp only [D]; ring
  let q1 := (f b - f a - 4 * D)/(b - a)
  let q2 := 4 * D/(b - a)^2
  have Pe (t) : P t = f a + q1 * (t - a) + q2 * (t - a)^2 := by simp only [P, q1, q2]; field_simp; ring
  have sq2 (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have cu3 (t : ℝ) : HasDerivAt (fun s : ℝ => s^3) (3 * t^2) t := by simpa using hasDerivAt_pow 3 t
  let e2 := -(a + b + c); let e1 := a*b + a*c + b*c; let e0 := -(a*b*c)
  let p2 := q2 + K * e2; let p1 := q1 - 2 * a * q2 + K * e1; let p0 := f a - q1 * a + q2 * a^2 + K * e0
  have ge (t) : g t = f t - (K * t^3 + p2 * t^2 + p1 * t + p0) := by simp only [g, W, Pe, p2, p1, p0, e2, e1, e0]; ring
  have G1 : ∀ x ∈ Set.Icc a b, HasDerivAt g (f1 x - (3 * K * x^2 + 2 * p2 * x + p1)) x := fun x hx => by
    have : g = fun t => f t - (K * t^3 + p2 * t^2 + p1 * t + p0) := funext ge
    rw [this]
    exact ((d1 x hx).sub ((((cu3 x).const_mul K).add ((sq2 x).const_mul p2)).add ((hasDerivAt_id x).const_mul p1) |>.add_const p0)).congr_deriv (by ring)
  have G2 : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => f1 x - (3 * K * x^2 + 2 * p2 * x + p1)) (f2 x - (6 * K * x + 2 * p2)) x := fun x hx =>
    ((d2 x hx).sub (((sq2 x).const_mul (3 * K)).add ((hasDerivAt_id x).const_mul (2 * p2)) |>.add_const p1)).congr_deriv (by ring)
  have G3 : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => f2 x - (6 * K * x + 2 * p2)) (f3 x - 6 * K) x := fun x hx =>
    ((d3 x hx).sub (((hasDerivAt_id x).const_mul (6 * K)).add_const (2 * p2))).congr_deriv (by ring)
  have ac : a < c := by simp only [c]; linarith
  have cb : c < b := by simp only [c]; linarith
  have au : a < u := by have := mul_pos w0 L; linarith
  have bu : u < b := by have := mul_pos (sub_pos.mpr w1) L; linarith
  have : ∃ x ∈ Set.Icc a b, f3 x - 6 * K = 0 := by
    rcases lt_or_gt_of_ne hw with h|h
    · have : u < c := by have := mul_pos (sub_pos.mpr h) L; linarith
      exact rolle3 G1 G2 G3 le_rfl au this cb le_rfl g_a g_u g_c g_b
    · have : c < u := by have := mul_pos (sub_pos.mpr h) L; linarith
      exact rolle3 G1 G2 G3 le_rfl ac this bu le_rfl g_a g_c g_u g_b
  obtain ⟨x, hx, k⟩ := this
  have K6 : |6 * K| ≤ M := by rw [← sub_eq_zero.mp k]; exact hM x hx
  have fu : f u - P u = K * W u := by simp only [K]; rw [div_mul_cancel₀ _ Wn]
  have Pu : P u = (1 - w) * f a + w * f b - 4 * (w * (1 - w)) * D := by
    simp only [P]; rw [ua, mul_div_cancel_right₀ _ L.ne']; ring
  have bnd : -(K * W u) ≤ 641501 / 80000000 * M * (b - a)^3 := by
    have k1 := kappa w h0 h1
    have : |K * W u| ≤ 641501 / 80000000 * M * (b - a)^3 := by
      rw [Wu, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (b - a)^3 by positivity)]
      have k2 : |K| ≤ M / 6 := by rw [abs_mul] at K6; norm_num at K6; linarith
      have := mul_le_mul k2 k1 (abs_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (b - a)^3 by positivity)
      linarith
    exact (neg_le_abs _).trans this
  show (1 - w) * f a + w * f b - f u ≤ 4 * (w * (1 - w)) * D + _
  linarith
end P24.Ang
