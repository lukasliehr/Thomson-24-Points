import P24.PlanOneData
import P24.PlanQuadFace

/-! A pair with exactly one common neighbour (S24): real estimates for one face at the common neighbour. -/

namespace P24.Plan.One
open CaseGeometry
noncomputable section
set_option maxRecDepth 10000

/-- bound for the outer spoke -/
def Eo (t : ℝ) : ℝ := if 0.54 ≤ t then ev ES t / 2 ^ 12 else ev EW t / 2 ^ 12
/-- transfer at a strong inner spoke -/
def ts (t : ℝ) : ℝ := ev tS t / 2 ^ 26
/-- transfer at a weak inner spoke -/
def tw (t : ℝ) : ℝ := ev tW t / 2 ^ 26
/-- factor of the hinge term -/
def mu : ℝ := (mH : ℝ) / 2 ^ 15
/-- the hinge term of the edge `u` in the face `u, v, w` -/
def hin (u v w : ℝ) : ℝ := (1 + u - v - w) * (cf v * cf w)

theorem mu_pos : 0 < mu := by norm_num [mu, mH]
theorem mu_le : mu ≤ 0.507 := by norm_num [mu, mH]

theorem ts_range {t : ℝ} (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ts t ≤ 0 ∧ -0.51 ≤ ts t := by
  unfold ts; simp only [tS, ev_cons, ev_nil]; push_cast
  constructor <;> norm_num <;> linarith

/-- the square roots and the quadratic bound of the angle, with a further term `ch` -/
theorem sectc {a b r1 r2 q : Poly} {err m0 m1 m2 e1 e2 : ℤ} {u v w θ Z ch δ : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811)
    (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hq : q = [nth q 0, nth q 1, nth q 2]) (ang : ev q (Quad.co u v w) / ((2 ^ 16 : ℤ) : ℝ) ≤ θ)
    (sup : Supported w u v) (mn : 0 ≤ (m0 : ℝ) + m1 * u + m2 * v)
    (pos : 0 < tEval (Twin.t1T a b [] r1 r2 0 65536 (nth q 0) (nth q 1) (nth q 2) err m0 m1 m2) u v w + 2 ^ 72 * Z)
    (hz : Z - δ ≤ ch * ((1 - u ^ 2) * (1 - v ^ 2)))
    (he : |(nth q 1 : ℝ) / 2 ^ 16| * (3 / 4) * (((e1 : ℝ) + e2) / 2 ^ 20) + δ ≤ (err : ℝ) / 2 ^ 72) :
    -(ev a u / 2 ^ 26) - ev b v / 2 ^ 26 < θ + ch := by
  have hR : 0 < (1 - u ^ 2) * (1 - v ^ 2) := mul_pos (by nlinarith) (by nlinarith)
  obtain ⟨q0, h0⟩ : ∃ z, z = nth q 0 := ⟨_, rfl⟩
  obtain ⟨q1, h1⟩ : ∃ z, z = nth q 1 := ⟨_, rfl⟩
  obtain ⟨q2, h2⟩ : ∃ z, z = nth q 2 := ⟨_, rfl⟩
  rw [← h0, ← h1, ← h2] at hq pos
  rw [← h1] at he
  have ang' : (q0 : ℝ) / 2 ^ 16 + q1 / 2 ^ 16 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) +
      q2 / 2 ^ 16 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) ^ 2 ≤ θ := by
    rw [hq] at ang
    simp only [ev_cons, ev_nil] at ang
    refine le_trans (le_of_eq ?_) ang
    unfold Quad.co; push_cast; ring
  have co := Twin.corner (F := 1) zero_le_one u0 u1 v0 v1 w0 w1 n1 n2 e10 e11 ang'
  rw [Twin.t1T_ev, ev_nil] at pos
  have s : 0 ≤ (m0 + m1 * u + m2 * v) * ((1 - u ^ 2) * (1 - v ^ 2)) *
      (2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 14112 * ((1 - u) * (1 - v) * (1 - w))) := by
    refine mul_nonneg (mul_nonneg mn hR.le) ?_
    have := sup.2
    unfold gram3 at this
    norm_num at this
    linarith
  simp only [one_mul] at co
  push_cast at pos
  refine lt_of_mul_lt_mul_right ?_ hR.le
  clear ang ang' hq sup
  set R := (1 - u ^ 2) * (1 - v ^ 2)
  set Y := ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)
  set S := (m0 + m1 * u + m2 * v) * R * (2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 14112 * ((1 - u) * (1 - v) * (1 - w)))
  linarith

section
variable {u v w : ℝ}

theorem charge_err (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811) :
    ev [mH] u / 2 ^ 16 * (w + v - 1 - u) * (2 * (ev Deg.ph v / 2 ^ 20 * (ev Deg.ph w / 2 ^ 20))) * ((1 - u ^ 2) * (1 - v ^ 2)) -
      0.00026 ≤ -(mu * hin u v w) * ((1 - u ^ 2) * (1 - v ^ 2)) := by
  have nv := Deg.ph_near v0 v1
  have nw := Deg.ph_near w0 w1
  have cv := Deg.cf_le v1; have cw := Deg.cf_le w1
  have cv0 := cf_pos (show v < 1 by linarith); have cw0 := cf_pos (show w < 1 by linarith)
  have R0 : 0 ≤ (1 - u ^ 2) * (1 - v ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  have R1 : (1 - u ^ 2) * (1 - v ^ 2) ≤ 0.6 := by
    have a : 1 - u ^ 2 ≤ 0.84 := by nlinarith
    have b : 1 - v ^ 2 ≤ 0.71 := by nlinarith
    have b0 : 0 ≤ 1 - v ^ 2 := by nlinarith
    calc (1 - u ^ 2) * (1 - v ^ 2) ≤ 0.84 * 0.71 := by gcongr
      _ ≤ 0.6 := by norm_num
  have p0 := mu_pos.le
  have p1 := mu_le
  have e : ev [mH] u / 2 ^ 16 = mu / 2 := by simp only [ev_cons, ev_nil, mu]; ring
  rw [e, hin]
  set R := (1 - u ^ 2) * (1 - v ^ 2)
  set x := cf v; set y := cf w; set p := ev Deg.ph v / 2 ^ 20; set q := ev Deg.ph w / 2 ^ 20
  obtain ⟨s, sd⟩ : ∃ s, s = w + v - 1 - u := ⟨_, rfl⟩
  have hs : |s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hd : |p * q - x * y| ≤ 3.27 * (523 / 2 ^ 20) := by
    have e : p * q - x * y = -((x - p) * y) - p * (y - q) := by ring
    have p2 : |p| ≤ 1.64 := by
      have := abs_le.mp nv
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos cw0]
    calc |x - p| * y + |p| * |y - q| ≤ 523 / 2 ^ 20 * 1.63 + 1.64 * (523 / 2 ^ 20) := by gcongr
      _ = _ := by norm_num
  have : |mu * s * (p * q - x * y) * R| ≤ 0.00026 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg R0]
    calc mu * |s| * |p * q - x * y| * R ≤ 0.507 * (1 / 2) * (3.27 * (523 / 2 ^ 20)) * 0.6 := by gcongr
      _ ≤ _ := by norm_num
  have := le_of_abs_le this
  have g : 1 + u - v - w = -s := by rw [sd]; ring
  rw [← sd, g]
  linarith

theorem cos_top' (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w1 : w < 0.811) :
    Quad.co u v w ≤ 0.77 := by
  unfold Quad.co
  have a : 0 < 1 - u ^ 2 := by nlinarith
  have b : 0 < 1 - v ^ 2 := by nlinarith
  rcases le_total (w - u * v) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans (by norm_num)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos a b)), show (0.77:ℝ) = Real.sqrt (0.77 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have m0 : 0.2916 ≤ u * v := by nlinarith
  have m1 : u * v ≤ 0.657721 := by nlinarith
  have d1 : (u - v) ^ 2 ≤ 0.271 ^ 2 := by apply sq_le_sq'; all_goals linarith
  have g : 0 ≤ (0.657721 - u ^ 2) * (0.657721 - v ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  have key : (0.811 - u * v) ^ 2 ≤ 0.77 ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2)) := by
    obtain ⟨m, hm⟩ : ∃ m, m = u * v := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = u ^ 2 + v ^ 2 := ⟨_, rfl⟩
    have d1' : s - 2 * m ≤ 0.271 ^ 2 := by rw [hs, hm]; linarith
    have g' : 0.657721 * s ≤ 0.657721 ^ 2 + m ^ 2 := by rw [hs, hm]; linarith
    have goal : (0.811 - m) ^ 2 ≤ 0.77 ^ 2 * (1 - s + m ^ 2) := by
      rw [← hm] at m0 m1
      rcases le_total m 0.44 with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr m0) (sub_nonneg.mpr h)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m1)]
    rw [hs, hm] at goal
    linarith
  exact le_trans (by gcongr) key

local macro "ac " a:ident b:ident c:ident : term => `(acos_sound (by norm_num)
  (uni_sound $a (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  (uni_sound $b (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  (uni_sound $c (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith)))

theorem A' (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ Quad.co u v w) : Eo u + ts v < angle w u v := by
  have hh := cos_top' u0 u1 v0 v1 w1
  have : -(ev fAA u / 2 ^ 26) - ev fAB v / 2 ^ 26 < angle w u v := by
    refine Quad.sect (Quad.sc u0) u1 (Quad.sc v0) v1 w0 w1 (Twin.rS_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
      (ac QA1 QA2 QA3) sup ?_ (box_pos fAC fAG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · norm_num [fAM]; linarith
    all_goals norm_num [fAP, fAE, nth, QA]
    all_goals linarith
  rw [Eo, if_pos u0, ts]; refine lt_of_le_of_lt (le_of_eq ?_) this
  simp only [fAA, fAB, ES, tS, ev_cons, ev_nil]; push_cast; ring
theorem B' (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ Quad.co u v w) : -ts u - ts v < angle w u v := by
  have hh := cos_top' u0 u1 v0 v1 w1
  have : -(ev fBA u / 2 ^ 26) - ev fBB v / 2 ^ 26 < angle w u v := by
    refine Quad.sect (Quad.sc u0) u1 (Quad.sc v0) v1 w0 w1 (Twin.rS_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
      (ac QB1 QB2 QB3) sup ?_ (box_pos fBC fBG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · norm_num [fBM] <;> linarith
    all_goals norm_num [fBP, fBE, nth, QB]
    all_goals linarith
  unfold ts; refine lt_of_le_of_lt (le_of_eq ?_) this
  simp only [fBA, fBB, tS, ev_cons, ev_nil]
theorem C' (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ Quad.co u v w) : Eo u + ts v < angle w u v := by
  have hh : Quad.co u v w ≤ 0.9 := cos_top u0 (by linarith) (Quad.sc v0) v1 w1
  have : -(ev fCA u / 2 ^ 26) - ev fCB v / 2 ^ 26 < angle w u v := by
    refine Quad.sect u0 (by linarith) (Quad.sc v0) v1 (Quad.sc w0) w1 (Twin.rW_near u0 u1) (Twin.rS_near v0 v1) (by norm_num)
      (by norm_num) rfl (ac QC1 QC2 QC3) sup ?_ (box_pos fCC fCG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · norm_num [fCM] <;> linarith
    all_goals norm_num [fCP, fCE, nth, QC]
    all_goals linarith
  rw [Eo, if_neg (not_le.mpr u1), ts]; refine lt_of_le_of_lt (le_of_eq ?_) this
  simp only [fCA, fCB, EW, tS, ev_cons, ev_nil]; push_cast; ring
theorem H' (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ Quad.co u v w) : tw u + Eo v + mu * hin u v w < angle w u v := by
  have hh : Quad.co u v w ≤ 0.9 := cos_top u0 (by linarith) (Quad.sc v0) v1 w1
  have pos : 0 < tEval fHS u v w := by
    refine box_pos fHC fHG rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fHP]
    all_goals linarith
  rw [fHS, tEval_append, Deg.chgT_ev] at pos
  have := sectc u0 (by linarith) (Quad.sc v0) v1 (Quad.sc w0) w1 (Twin.rW_near u0 u1) (Twin.rS_near v0 v1) (by norm_num)
    (by norm_num) rfl (ac QH1 QH2 QH3) sup (by norm_num [fHM] <;> linarith) pos (charge_err u0 u1 v0 v1 w0 w1)
    (by norm_num [fHE, nth, QH])
  have e : tw u + Eo v = -(ev fHA u / 2 ^ 26) - ev fHB v / 2 ^ 26 := by
    rw [Eo, if_pos v0, tw]; simp only [fHA, fHB, ES, tW, ev_cons, ev_nil]; push_cast; ring
  change _ < angle w u v + _ at this
  linarith
theorem G' (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ Quad.co u v w) : -tw u - ts v + mu * hin u v w < angle w u v := by
  have hh : Quad.co u v w ≤ 0.9 := cos_top u0 (by linarith) (Quad.sc v0) v1 w1
  have pos : 0 < tEval fGS u v w := by
    refine box_pos fGC fGG rfl ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fGP]
    all_goals linarith
  rw [fGS, tEval_append, Deg.chgT_ev] at pos
  have := sectc u0 (by linarith) (Quad.sc v0) v1 (Quad.sc w0) w1 (Twin.rW_near u0 u1) (Twin.rS_near v0 v1) (by norm_num)
    (by norm_num) rfl (ac QG1 QG2 QG3) sup (by norm_num [fGM] <;> linarith) pos (charge_err u0 u1 v0 v1 w0 w1)
    (by norm_num [fGE, nth, QG])
  have e : -tw u - ts v = -(ev fGA u / 2 ^ 26) - ev fGB v / 2 ^ 26 := by
    unfold tw ts; simp only [fGA, fGB, tS, tW, ev_cons, ev_nil]
  change _ < angle w u v + _ at this
  linarith

/-! ### The bounds of the outer spokes give the product -/

theorem sin_part {q : Poly} {t : ℝ} (h0 : 0 ≤ ev q t / 2 ^ 12) (h1 : ev q t / 2 ^ 12 ≤ 1.5) (k : 0 < ev (halfP q) t) (ht : t ^ 2 < 1) :
    0.257 < (1 - t ^ 2) * Real.sin (ev q t / 2 ^ 12) ^ 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = ev q t / 2 ^ 12 := ⟨_, rfl⟩
  have eq : ev q t = 4096 * x := by rw [hx]; ring
  have sp : ev (sinP q) t = 5040 * 4096 ^ 9 * Ss 3 x := by
    rw [sinP, ev_mul, hom_fst _ _ _ t (y := x ^ 2) (by simp only [ev_mul, ev_cons, ev_nil, eq]; push_cast; ring), eq]
    simp only [ev_cons, ev_nil, List.length_cons, List.length_nil, Ss, pw]
    norm_num [Nat.factorial]; ring
  have s := (taylor 3).2 x (by rw [hx]; exact h0)
  have s0 : 0 ≤ Ss 3 x := by
    have x0 : 0 ≤ x := by rw [hx]; exact h0
    have x1 : x ≤ 1.5 := by rw [hx]; exact h1
    have x2 : x ^ 2 ≤ 2.25 := by nlinarith
    have : Ss 3 x = x * (1 - x ^ 2 / 6 + x ^ 4 / 120 * (1 - x ^ 2 / 42)) := by
      simp only [Ss, pw]; norm_num [Nat.factorial]; ring
    rw [this]
    have a : 0 ≤ x ^ 4 / 120 * (1 - x ^ 2 / 42) := mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg x0 (by linarith)
  have le : Ss 3 x ≤ Real.sin x := by norm_num at s; linarith
  rw [halfP, ev_sub, ev_smul, ev_mul, ev_mul, sp] at k
  simp only [ev_cons, ev_nil] at k
  push_cast at k
  have k' : 0.257 < (1 - t ^ 2) * Ss 3 x ^ 2 := by
    have : 0 < (5040 * 4096 ^ 9 : ℝ) ^ 2 * (1000 * ((1 - t ^ 2) * Ss 3 x ^ 2) - 257) := by
      refine lt_of_lt_of_eq k ?_; ring
    have := (mul_pos_iff_of_pos_left (by positivity)).mp this
    linarith
  rw [← hx]
  have : Ss 3 x ^ 2 ≤ Real.sin x ^ 2 := by gcongr
  nlinarith

theorem Eo_half {t : ℝ} (h0 : 0.4112 < t) (h1 : t < 0.811) : 0 ≤ Eo t ∧ Eo t ≤ 1.5 ∧
    0.257 < (1 - t ^ 2) * Real.sin (Eo t) ^ 2 := by
  have t2 : t ^ 2 < 1 := by nlinarith
  unfold Eo; split_ifs with h
  · have r0 : 0 ≤ ev ES t / 2 ^ 12 := by simp only [ES, ev_cons, ev_nil]; push_cast; norm_num; nlinarith
    have r1 : ev ES t / 2 ^ 12 ≤ 1.5 := by simp only [ES, ev_cons, ev_nil]; push_cast; norm_num; nlinarith
    exact ⟨r0, r1, sin_part r0 r1 (uni_sound ESk (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith)) t2⟩
  · push Not at h
    have r0 : 0 ≤ ev EW t / 2 ^ 12 := by simp only [EW, ev_cons, ev_nil]; push_cast; norm_num; nlinarith
    have r1 : ev EW t / 2 ^ 12 ≤ 1.5 := by simp only [EW, ev_cons, ev_nil]; push_cast; norm_num; nlinarith
    exact ⟨r0, r1, sin_part r0 r1 (uni_sound EWk (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith)) t2⟩

/-- An angle of at least `Eo u + Eo v` gives a product below `.486`. -/
theorem small {α x : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (lo : Eo u + Eo v < α)
    (hi : α ≤ Real.pi) (e : x = u * v + Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) * Real.cos α) : x < 0.486 := by
  -- the smaller angle with `(1 - t^2) sin^2 = .257`
  have half {t : ℝ} (t0 : 0.4112 < t) (t1 : t < 0.811) : ∃ y, 0 ≤ y ∧ y ≤ Eo t ∧ y ≤ Real.pi / 2 ∧
      Real.sqrt (1 - t ^ 2) * Real.sin y = Real.sqrt 0.257 ∧ t ^ 2 + (Real.sqrt (1 - t ^ 2) * Real.cos y) ^ 2 = 0.743 := by
    obtain ⟨a, b, c⟩ := Eo_half t0 t1
    have p : 0 < 1 - t ^ 2 := by nlinarith
    have s0 := Real.sqrt_pos.mpr p
    have sq := Real.sq_sqrt p.le
    have d0 := Real.sqrt_nonneg (0.257:ℝ)
    have dq := Real.sq_sqrt (show (0:ℝ) ≤ 0.257 by norm_num)
    have pi := Real.pi_gt_three
    have sn : 0 ≤ Real.sin (Eo t) := Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith)
    have le : Real.sqrt 0.257 ≤ Real.sqrt (1 - t ^ 2) * Real.sin (Eo t) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, dq, sq]; exact c.le
    have le' : Real.sqrt 0.257 / Real.sqrt (1 - t ^ 2) ≤ Real.sin (Eo t) := by
      rw [div_le_iff₀ s0]; linarith
    have r1 : Real.sqrt 0.257 / Real.sqrt (1 - t ^ 2) ≤ 1 := le'.trans (Real.sin_le_one _)
    have r0 : 0 ≤ Real.sqrt 0.257 / Real.sqrt (1 - t ^ 2) := by positivity
    have sy : Real.sqrt (1 - t ^ 2) * Real.sin (Real.arcsin (Real.sqrt 0.257 / Real.sqrt (1 - t ^ 2))) = Real.sqrt 0.257 := by
      rw [Real.sin_arcsin (by linarith) r1]; field_simp
    refine ⟨Real.arcsin (Real.sqrt 0.257 / Real.sqrt (1 - t ^ 2)), Real.arcsin_nonneg.mpr r0, ?_, Real.arcsin_le_pi_div_two _, sy, ?_⟩
    · rw [Real.arcsin_le_iff_le_sin ⟨by linarith, r1⟩ ⟨by linarith, by linarith⟩]; exact le'
    · rw [mul_pow, Real.cos_sq', mul_sub, sq]
      have := congrArg (· ^ 2) sy
      simp only [mul_pow, dq, sq] at this
      rw [this]; ring
  obtain ⟨y, y0, y1, y2, y3, y4⟩ := half u0 u1
  obtain ⟨z, z0, z1, z2, z3, z4⟩ := half v0 v1
  have c1 : Real.cos α < Real.cos (y + z) := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hi (by linarith)
  have p1 : 0 < 1 - u ^ 2 := by nlinarith
  have p2 : 0 < 1 - v ^ 2 := by nlinarith
  rw [e, Real.sqrt_mul p1.le]
  have s0 := mul_pos (Real.sqrt_pos.mpr p1) (Real.sqrt_pos.mpr p2)
  have := mul_lt_mul_of_pos_left c1 s0
  have ex : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * Real.cos (y + z) =
      (Real.sqrt (1 - u ^ 2) * Real.cos y) * (Real.sqrt (1 - v ^ 2) * Real.cos z) -
      (Real.sqrt (1 - u ^ 2) * Real.sin y) * (Real.sqrt (1 - v ^ 2) * Real.sin z) := by rw [Real.cos_add]; ring
  rw [ex, y3, z3, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.257)] at this
  nlinarith [sq_nonneg (u - v), sq_nonneg (Real.sqrt (1 - u ^ 2) * Real.cos y - Real.sqrt (1 - v ^ 2) * Real.cos z)]
end
end
end P24.Plan.One
