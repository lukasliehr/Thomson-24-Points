import P24.PlanQuadData
import P24.PlanTurn

/-! The angle between two neighbours that are at least three faces apart: real estimates (S22). -/

namespace P24.Plan.Quad
open CaseGeometry
noncomputable section
set_option maxRecDepth 10000

def Eo (t : ℝ) : ℝ := ev E t / 2 ^ 26
def ta (t : ℝ) : ℝ := if 0.54 ≤ t then ev tS t / 2 ^ 26 else ev tW t / 2 ^ 26

theorem Eo_eq (t : ℝ) : Eo t = (78427890 - 27347660 * t) / 2 ^ 26 := by
  simp only [Eo, E, ev_cons, ev_nil]; push_cast; ring

theorem ta_neg {t : ℝ} (h0 : 0.4112 < t) : ta t ≤ 0 := by
  unfold ta; split_ifs with h
  · simp only [tS, ev_cons, ev_nil]; push_cast; linarith
  · push Not at h
    simp only [tW, ev_cons, ev_nil]; push_cast; linarith

/-- the cosine of the angle -/
def co (u v w : ℝ) : ℝ := (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))

theorem sect {a b r1 r2 q : Poly} {err m0 m1 m2 e1 e2 : ℤ} {u v w θ : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811)
    (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hq : q = [nth q 0, nth q 1, nth q 2]) (ang : ev q (co u v w) / ((2 ^ 16 : ℤ) : ℝ) ≤ θ)
    (sup : Supported w u v) (mn : 0 ≤ (m0 : ℝ) + m1 * u + m2 * v)
    (pos : 0 < tEval (Twin.t1T a b [] r1 r2 0 65536 (nth q 0) (nth q 1) (nth q 2) err m0 m1 m2) u v w)
    (he : |(nth q 1 : ℝ) / 2 ^ 16| * (3 / 4) * (((e1 : ℝ) + e2) / 2 ^ 20) ≤ (err : ℝ) / 2 ^ 72) :
    -(ev a u / 2 ^ 26) - ev b v / 2 ^ 26 < θ := by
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
    unfold co; push_cast; ring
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

theorem angle_swap (w u v : ℝ) : angle w u v = angle w v u := by
  unfold angle; rw [mul_comm u v, mul_comm (1 - u ^ 2)]

theorem sc {t : ℝ} (h : 0.54 ≤ t) : 0.4112 < t := by linarith

local macro "ac " a:ident b:ident c:ident : term => `(acos_sound (by norm_num)
  (uni_sound $a (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  (uni_sound $b (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  (uni_sound $c (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith)))

theorem ASS (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) (hh : co u v w ≤ 0.9) :
    -(ev fASSA u / 2 ^ 26) - ev fASSB v / 2 ^ 26 < angle w u v := by
  refine sect (sc u0) u1 (sc v0) v1 w0 w1 (Twin.rS_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
    (ac QASS1 QASS2 QASS3) sup ?_ (box_pos fASSC fASSG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · norm_num [fASSM]; linarith
  all_goals norm_num [fASSP, fASSE, nth, QASS]
  all_goals linarith
theorem AWS (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) (hh : co u v w ≤ 0.9) :
    -(ev fAWSA u / 2 ^ 26) - ev fAWSB v / 2 ^ 26 < angle w u v := by
  refine sect u0 (by linarith) (sc v0) v1 w0 w1 (Twin.rW_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
    (ac QAWS1 QAWS2 QAWS3) sup ?_ (box_pos fAWSC fAWSG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · norm_num [fAWSM]; linarith
  all_goals norm_num [fAWSP, fAWSE, nth, QAWS]
  all_goals linarith
theorem ASW (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.54) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) (hh : co u v w ≤ 0.9) :
    -(ev fASWA u / 2 ^ 26) - ev fASWB v / 2 ^ 26 < angle w u v := by
  refine sect (sc u0) u1 v0 (by linarith) w0 w1 (Twin.rS_near u0 u1) (Twin.rW_near v0 v1) (by norm_num) (by norm_num) rfl
    (ac QASW1 QASW2 QASW3) sup ?_ (box_pos fASWC fASWG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · norm_num [fASWM]; linarith
  all_goals norm_num [fASWP, fASWE, nth, QASW]
  all_goals linarith
theorem BSS (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) (hh : co u v w ≤ 0.9) :
    -(ev fBSSA u / 2 ^ 26) - ev fBSSB v / 2 ^ 26 < angle w u v := by
  refine sect (sc u0) u1 (sc v0) v1 w0 w1 (Twin.rS_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
    (ac QBSS1 QBSS2 QBSS3) sup ?_ (box_pos fBSSC fBSSG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · norm_num [fBSSM]
  all_goals norm_num [fBSSP, fBSSE, nth, QBSS]
  all_goals linarith
theorem BWS (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) (hh : co u v w ≤ 0.9) :
    -(ev fBWSA u / 2 ^ 26) - ev fBWSB v / 2 ^ 26 < angle w u v := by
  refine sect u0 (by linarith) (sc v0) v1 w0 w1 (Twin.rW_near u0 u1) (Twin.rS_near v0 v1) (by norm_num) (by norm_num) rfl
    (ac QBWS1 QBWS2 QBWS3) sup ?_ (box_pos fBWSC fBWSG rfl ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · norm_num [fBWSM]; linarith
  all_goals norm_num [fBWSP, fBWSE, nth, QBWS]
  all_goals linarith

/-- outer face -/
theorem outer (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (st : 0.54 ≤ u ∨ 0.54 ≤ v) (sup : Supported w u v) (hc : -(1 / 2) ≤ co u v w) :
    Eo u + 1 / 256 + ta v < angle w u v := by
  have hh : co u v w ≤ 0.9 := cos_top u0 u1 v0 v1 w1
  rw [Eo_eq]
  unfold ta
  by_cases a : 0.54 ≤ u
  · by_cases b : 0.54 ≤ v
    · have := ASS a u1 b v1 w0 w1 sup hc hh
      rw [if_pos b]; refine lt_of_le_of_lt ?_ this
      simp only [fASSA, fASSB, tS, ev_cons, ev_nil]; push_cast; linarith
    · have := ASW a u1 v0 (by linarith) w0 w1 sup hc hh
      rw [if_neg b]; refine lt_of_le_of_lt ?_ this
      simp only [fASWA, fASWB, tW, ev_cons, ev_nil]; push_cast; linarith
  · have b := st.resolve_left a
    have := AWS u0 (by linarith) b v1 w0 w1 sup hc hh
    rw [if_pos b]; refine lt_of_le_of_lt ?_ this
    simp only [fAWSA, fAWSB, tS, ev_cons, ev_nil]; push_cast; linarith

/-- inner face -/
theorem inner (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (st : 0.54 ≤ u ∨ 0.54 ≤ v) (sup : Supported w u v) (sup' : Supported w v u) (hc : -(1 / 2) ≤ co u v w) :
    -ta u - ta v < angle w u v := by
  have hh : co u v w ≤ 0.9 := cos_top u0 u1 v0 v1 w1
  have cs : co v u w = co u v w := by unfold co; rw [mul_comm u v, mul_comm (1 - u ^ 2)]
  unfold ta
  by_cases a : 0.54 ≤ u
  · by_cases b : 0.54 ≤ v
    · have := BSS a u1 b v1 w0 w1 sup hc hh
      rw [if_pos b, if_pos a]; refine lt_of_le_of_lt ?_ this
      simp only [fBSSA, fBSSB, tS, ev_cons, ev_nil]; push_cast; linarith
    · have := BWS v0 (by linarith) a u1 w0 w1 sup' (cs ▸ hc) (cs ▸ hh)
      rw [if_neg b, if_pos a, angle_swap]; refine lt_of_le_of_lt ?_ this
      simp only [fBWSA, fBWSB, tW, tS, ev_cons, ev_nil]; push_cast; linarith
  · have b := st.resolve_left a
    have := BWS u0 (by linarith) b v1 w0 w1 sup hc hh
    rw [if_pos b, if_neg a]; refine lt_of_le_of_lt ?_ this
    simp only [fBWSA, fBWSB, tW, tS, ev_cons, ev_nil]; push_cast; linarith

/-- `cos (2 E(t)) ≤ -(1 - t) / (1 + t)` -/
theorem spoke {t : ℝ} (h0 : 0.4112 < t) (h1 : t < 0.811) : Real.pi / 2 ≤ 2 * Eo t ∧ 2 * Eo t ≤ Real.pi ∧
    Real.cos (2 * Eo t) ≤ -((1 - t) / (1 + t)) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d4
  have e := Eo_eq t
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * Eo t - 1.5708 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy, e]; norm_num; linarith
  have y1 : y ≤ 1 := by rw [hy, e]; norm_num; linarith
  refine ⟨by linarith, by linarith, ?_⟩
  have s : Real.sin y ≤ Real.sin (2 * Eo t - Real.pi / 2) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  rw [Real.sin_sub_pi_div_two] at s
  have t3 := (taylor 1).2 y y0
  norm_num [Ss, pw, Nat.factorial] at t3
  have key : (1 - t) / (1 + t) ≤ y - y ^ 3 / 6 := by
    rw [div_le_iff₀ (by linarith), hy, e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h0.le) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.le) (sub_nonneg.mpr h1.le)) (sub_nonneg.mpr h0.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h0.le) (sub_nonneg.mpr h1.le)) (sub_nonneg.mpr h1.le),
      sq_nonneg (t - 0.6)]
  linarith

/-- Conclusion for the product. -/
theorem far {α x : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (lo : Eo u + Eo v < α)
    (hi : α ≤ Real.pi) (e : x = u * v + Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) * Real.cos α) : x < u + v - 1 := by
  obtain ⟨a1, a2, a3⟩ := spoke u0 u1
  obtain ⟨b1, b2, b3⟩ := spoke v0 v1
  have p := Real.pi_pos
  have c1 : Real.cos α < Real.cos (Eo u + Eo v) := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hi lo
  have c0 : Real.cos (Eo u + Eo v) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have id : Real.cos (2 * Eo u) * Real.cos (2 * Eo v) ≤ Real.cos (Eo u + Eo v) ^ 2 := by
    have h : Real.cos (Eo u + Eo v) ^ 2 - Real.cos (2 * Eo u) * Real.cos (2 * Eo v) = Real.sin (Eo u - Eo v) ^ 2 := by
      rw [Real.cos_add, Real.sin_sub, Real.cos_two_mul, Real.cos_two_mul]
      have h1 := Real.sin_sq_add_cos_sq (Eo u)
      have h2 := Real.sin_sq_add_cos_sq (Eo v)
      have h3 : Real.sin (Eo u) ^ 2 = 1 - Real.cos (Eo u) ^ 2 := by linarith
      have h4 : Real.sin (Eo v) ^ 2 = 1 - Real.cos (Eo v) ^ 2 := by linarith
      ring_nf
      rw [h3, h4]; ring
    nlinarith [sq_nonneg (Real.sin (Eo u - Eo v))]
  have pu : 0 < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
  have pv : 0 < (1 - v) / (1 + v) := div_pos (by linarith) (by linarith)
  have low : (1 - u) / (1 + u) * ((1 - v) / (1 + v)) ≤ Real.cos (Eo u + Eo v) ^ 2 := by
    refine le_trans ?_ id
    nlinarith
  have hR : 0 < (1 - u ^ 2) * (1 - v ^ 2) := mul_pos (by nlinarith) (by nlinarith)
  have s0 := Real.sqrt_pos.mpr hR
  have sq := Real.sq_sqrt hR.le
  set s := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
  have k : (1 - u) * (1 - v) ≤ s * -Real.cos (Eo u + Eo v) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg s0.le (by linarith)) |>.2
    rw [mul_pow s, sq, neg_sq]
    have := mul_le_mul_of_nonneg_left low hR.le
    refine le_trans (le_of_eq ?_) this
    have n1 : (1 + u) ≠ 0 := by linarith
    have n2 : (1 + v) ≠ 0 := by linarith
    field_simp; ring
  have := mul_lt_mul_of_pos_left c1 s0
  rw [e]; nlinarith
end
end
end P24.Plan.Quad
