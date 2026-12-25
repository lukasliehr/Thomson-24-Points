import P24.PlanTwinFace

/-! The face inequalities for the twin case, all positions of the weak side. -/

namespace P24.Plan.Twin
open CaseGeometry
noncomputable section
set_option maxRecDepth 10000

theorem Fpos : (0:ℝ) ≤ Fi / 2 ^ 16 := by norm_num [Fi]

theorem absQ : |(Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16)| = (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) :=
  abs_of_nonneg (mul_nonneg Fpos (by norm_num))
theorem absR : |(Fi : ℝ) / 2 ^ 16 * (58115 / 2 ^ 16)| = (Fi : ℝ) / 2 ^ 16 * (58115 / 2 ^ 16) :=
  abs_of_nonneg (mul_nonneg Fpos (by norm_num))

theorem cornerQ {u v w : ℝ} {r1 r2 : Poly} {e1 e2 : ℤ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    Fi / 2 ^ 16 * (-764 / 2 ^ 16) * ((1 - u ^ 2) * (1 - v ^ 2)) + Fi / 2 ^ 16 * (68298 / 2 ^ 16) * (w - u * v) * (ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)) +
      Fi / 2 ^ 16 * (2388 / 2 ^ 16) * (w - u * v) ^ 2 - |(Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16)| * (3 / 4) * ((e1 + e2) / 2 ^ 20) ≤
      Fi / 2 ^ 16 * (Real.pi / 2 - angle w u v) * ((1 - u ^ 2) * (1 - v ^ 2)) :=
  corner (q0 := -764 / 2 ^ 16) (q1 := 68298 / 2 ^ 16) (q2 := 2388 / 2 ^ 16) (θ := Real.pi / 2 - angle w u v) Fpos u0 u1 v0 v1 w0 w1 n1 n2
    e10 e11 (by
      have h := Q_hi hc (cos_top u0 u1 v0 v1 w1)
      refine le_trans (le_of_eq ?_) h
      simp only [Q, ev_cons, ev_nil]; push_cast; ring)
theorem cornerR {u v w : ℝ} {r1 r2 : Poly} {e1 e2 : ℤ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    Fi / 2 ^ 16 * (-1016 / 2 ^ 16) * ((1 - u ^ 2) * (1 - v ^ 2)) + Fi / 2 ^ 16 * (58115 / 2 ^ 16) * (w - u * v) * (ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)) +
      Fi / 2 ^ 16 * (-16968 / 2 ^ 16) * (w - u * v) ^ 2 - |(Fi : ℝ) / 2 ^ 16 * (58115 / 2 ^ 16)| * (3 / 4) * ((e1 + e2) / 2 ^ 20) ≤
      Fi / 2 ^ 16 * (Real.pi / 2 - angle w u v) * ((1 - u ^ 2) * (1 - v ^ 2)) :=
  corner (q0 := -1016 / 2 ^ 16) (q1 := 58115 / 2 ^ 16) (q2 := -16968 / 2 ^ 16) (θ := Real.pi / 2 - angle w u v) Fpos u0 u1 v0 v1 w0 w1 n1 n2
    e10 e11 (by
      have h := R_hi hc (cos_top u0 u1 v0 v1 w1)
      refine le_trans (le_of_eq ?_) h
      simp only [R, ev_cons, ev_nil]; push_cast; ring)

theorem combine0 {a1 a2 g r1 r2 r3 : Poly} {err e1 e2 e3 : ℤ} {u v w G1 G2 G3 : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (g1 : ev a1 u / 2 ^ 26 < G1) (g2 : ev a2 v / 2 ^ 26 < G2)
    (g3 : ev g w / 2 ^ 26 < G3) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (n3 : |Real.sqrt (1 - w ^ 2) - ev r3 w / 2 ^ 20| ≤ (e3 : ℝ) / 2 ^ 20)
    (e10 : 0 ≤ e1) (e11 : e1 ≤ 7) (e20 : 0 ≤ e2) (e21 : e2 ≤ 7) (e30 : 0 ≤ e3)
    (hc : -(1 / 2) ≤ (v - u * w) / Real.sqrt ((1 - u ^ 2) * (1 - w ^ 2)))
    (hc' : -(1 / 2) ≤ (u - v * w) / Real.sqrt ((1 - v ^ 2) * (1 - w ^ 2)))
    (pos : 0 < tEval (t0 a1 a2 g r1 r2 r3 err) u v w)
    (he : (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) * (3 / 4) * ((e1 + e2 + 2 * e3) / 2 ^ 20) ≤ err / 2 ^ 72) :
    (C0 : ℝ) / 2 ^ 20 < G1 + G2 + G3 + Fi / 2 ^ 16 * ((Real.pi / 2 - angle v u w) + (Real.pi / 2 - angle u v w)) := by
  have k1 := cornerQ u0 u1 w0 w1 v0 v1 n1 n3 e10 e11 hc
  have k2 := cornerQ v0 v1 w0 w1 u0 u1 n2 n3 e20 e21 hc'
  rw [absQ] at k1 k2
  have U0 : 0 < 1 - u ^ 2 := by nlinarith only [u0, u1]
  have V0 : 0 < 1 - v ^ 2 := by nlinarith only [v0, v1]
  have W0 : 0 < 1 - w ^ 2 := by nlinarith only [w0, w1]
  have U1 : 1 - u ^ 2 ≤ 1 := by nlinarith only [u0, u1]
  have V1 : 1 - v ^ 2 ≤ 1 := by nlinarith only [v0, v1]
  have e1r : (0:ℝ) ≤ e1 := by exact_mod_cast e10
  have e2r : (0:ℝ) ≤ e2 := by exact_mod_cast e20
  have e3r : (0:ℝ) ≤ e3 := by exact_mod_cast e30
  have m1 := mul_le_mul_of_nonneg_right k1 V0.le
  have m2 := mul_le_mul_of_nonneg_right k2 U0.le
  have F0 := Fpos
  have d1 : (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) * (3 / 4) * ((e1 + e3) / 2 ^ 20) * (1 - v ^ 2) ≤
      (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) * (3 / 4) * ((e1 + e3) / 2 ^ 20) := mul_le_of_le_one_right (by positivity) V1
  have d2 : (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) * (3 / 4) * ((e2 + e3) / 2 ^ 20) * (1 - u ^ 2) ≤
      (Fi : ℝ) / 2 ^ 16 * (68298 / 2 ^ 16) * (3 / 4) * ((e2 + e3) / 2 ^ 20) := mul_le_of_le_one_right (by positivity) U1
  have hR := mul_pos (mul_pos U0 W0) V0
  rw [t0, t0T_ev, show nth Q 0 = -764 from rfl, show nth Q 1 = 68298 from rfl, show nth Q 2 = 2388 from rfl] at pos
  push_cast at pos
  have t2 : (ev a1 u + ev a2 v + ev g w) / 2 ^ 26 * ((1 - u ^ 2) * (1 - w ^ 2) * (1 - v ^ 2)) ≤
      (G1 + G2 + G3) * ((1 - u ^ 2) * (1 - w ^ 2) * (1 - v ^ 2)) := by
    apply mul_le_mul_of_nonneg_right _ hR.le; linarith
  refine lt_of_mul_lt_mul_right ?_ hR.le
  generalize angle v u w = θ at *
  generalize angle u v w = θ' at *
  generalize ev r1 u = R1 at *
  generalize ev r2 v = R2 at *
  generalize ev r3 w = R3 at *
  generalize ev a1 u + ev a2 v + ev g w = GG at *
  linarith

theorem combine1 {a1 a2 g r1 r2 : Poly} {err e1 e2 : ℤ} {u v w G1 G2 G3 : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (g1 : ev a1 u / 2 ^ 26 < G1) (g2 : ev a2 v / 2 ^ 26 < G2)
    (g3 : ev g w / 2 ^ 26 < G3) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)))
    (sup : 14112 * ((1 - u) * (1 - v) * (1 - w)) ≤ 2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2))
    (pos : 0 < tEval (t1 a1 a2 g r1 r2 err) u v w)
    (he : (Fi : ℝ) / 2 ^ 16 * (58115 / 2 ^ 16) * (3 / 4) * ((e1 + e2) / 2 ^ 20) ≤ err / 2 ^ 72) :
    (C1 : ℝ) / 2 ^ 20 < G1 + G2 + G3 + Fi / 2 ^ 16 * (Real.pi / 2 - angle w u v) := by
  have k1 := cornerR u0 u1 v0 v1 w0 w1 n1 n2 e10 e11 hc
  rw [absR] at k1
  have U0 : 0 < 1 - u ^ 2 := by nlinarith only [u0, u1]
  have V0 : 0 < 1 - v ^ 2 := by nlinarith only [v0, v1]
  have hR := mul_pos U0 V0
  rw [t1, t1T_ev, show nth R 0 = -1016 from rfl, show nth R 1 = 58115 from rfl, show nth R 2 = -16968 from rfl] at pos
  push_cast at pos
  have mu0 : (0:ℝ) ≤ m0 + m1 * u + m2 * v := by norm_num [m0, m1, m2]; linarith
  have s0 := mul_nonneg (mul_nonneg mu0 hR.le) (sub_nonneg.mpr sup)
  have t2 : (ev a1 u + ev a2 v + ev g w) / 2 ^ 26 * ((1 - u ^ 2) * (1 - v ^ 2)) ≤ (G1 + G2 + G3) * ((1 - u ^ 2) * (1 - v ^ 2)) := by
    apply mul_le_mul_of_nonneg_right _ hR.le; linarith
  refine lt_of_mul_lt_mul_right ?_ hR.le
  generalize (m0 + m1 * u + m2 * v : ℝ) * ((1 - u ^ 2) * (1 - v ^ 2)) *
      (2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 14112 * ((1 - u) * (1 - v) * (1 - w))) = Z at *
  generalize angle w u v = θ at *
  generalize ev r1 u = R1 at *
  generalize ev r2 v = R2 at *
  generalize ev a1 u + ev a2 v + ev g w = GG at *
  linarith

section
variable {u v w : ℝ}

/-- A face with both vertices. -/
theorem low0 (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (uv : 0.54 ≤ u ∨ 0.54 ≤ v) (uw : 0.54 ≤ u ∨ 0.54 ≤ w) (vw : 0.54 ≤ v ∨ 0.54 ≤ w)
    (hc : -(1 / 2) ≤ (v - u * w) / Real.sqrt ((1 - u ^ 2) * (1 - w ^ 2)))
    (hc' : -(1 / 2) ≤ (u - v * w) / Real.sqrt ((1 - v ^ 2) * (1 - w ^ 2))) :
    (C0 : ℝ) / 2 ^ 20 < (1 / 2 * gk rows 0 1 u + ev sp u / 2 ^ 26) + (1 / 2 * gk rows 0 1 v + ev sp v / 2 ^ 26) + 1 / 2 * gk rows 0 0 w +
      Fi / 2 ^ 16 * ((Real.pi / 2 - angle v u w) + (Real.pi / 2 - angle u v w)) := by
  have wss {u v w : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
      (hc : -(1 / 2) ≤ (v - u * w) / Real.sqrt ((1 - u ^ 2) * (1 - w ^ 2)))
      (hc' : -(1 / 2) ≤ (u - v * w) / Real.sqrt ((1 - v ^ 2) * (1 - w ^ 2))) :=
    combine0 (a1 := paW) (a2 := paS) (g := ppS) (r1 := rW) (r2 := rS) (r3 := rS) (err := t0wssE) u0 (by linarith) (by linarith) v1
      (by linarith) w1 (paW_lo u0 u1) (paS_lo v0 v1) (ppS_lo w0 w1) (rW_near u0 u1) (rS_near v0 v1) (rS_near w0 w1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc'
      (box_pos t0wssC t0wssA rfl (by norm_num [t0wssP]; linarith) (by norm_num [t0wssP]; linarith) (by norm_num [t0wssP]; linarith)
        (by norm_num [t0wssP]; linarith) (by norm_num [t0wssP]; linarith) (by norm_num [t0wssP]; linarith)) (by norm_num [Fi, t0wssE])
  rcases lt_or_ge u 0.54 with hu | hu
  · exact wss u0 hu (uv.resolve_left (not_le.mpr hu)) v1 (uw.resolve_left (not_le.mpr hu)) w1 hc hc'
  rcases lt_or_ge v 0.54 with hv | hv
  · have := wss v0 hv hu u1 (vw.resolve_left (not_le.mpr hv)) w1 hc' hc
    linarith
  rcases lt_or_ge w 0.54 with hw | hw
  · exact combine0 (a1 := paS) (a2 := paS) (g := ppW) (r1 := rS) (r2 := rS) (r3 := rW) (err := t0sswE) u0 u1 v0 v1 w0 w1
      (paS_lo hu u1) (paS_lo hv v1) (ppW_lo w0 hw) (rS_near hu u1) (rS_near hv v1) (rW_near w0 hw) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc'
      (box_pos t0sswC t0sswA rfl (by norm_num [t0sswP]; linarith) (by norm_num [t0sswP]; linarith) (by norm_num [t0sswP]; linarith)
        (by norm_num [t0sswP]; linarith) (by norm_num [t0sswP]; linarith) (by norm_num [t0sswP]; linarith)) (by norm_num [Fi, t0sswE])
  · exact combine0 (a1 := paS) (a2 := paS) (g := ppS) (r1 := rS) (r2 := rS) (r3 := rS) (err := t0sssE) u0 u1 v0 v1 w0 w1
      (paS_lo hu u1) (paS_lo hv v1) (ppS_lo hw w1) (rS_near hu u1) (rS_near hv v1) (rS_near hw w1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc'
      (box_pos t0sssC t0sssA rfl (by norm_num [t0sssP]; linarith) (by norm_num [t0sssP]; linarith) (by norm_num [t0sssP]; linarith)
        (by norm_num [t0sssP]; linarith) (by norm_num [t0sssP]; linarith) (by norm_num [t0sssP]; linarith)) (by norm_num [Fi, t0sssE])

/-- A face with one of the vertices. -/
theorem low1 (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (uv : 0.54 ≤ u ∨ 0.54 ≤ v) (uw : 0.54 ≤ u ∨ 0.54 ≤ w) (vw : 0.54 ≤ v ∨ 0.54 ≤ w)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)))
    (sup : 14112 * ((1 - u) * (1 - v) * (1 - w)) ≤ 2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2)) :
    (C1 : ℝ) / 2 ^ 20 < (1 / 2 * gk rows 0 1 u - ev sp u / 2 ^ 26) + 1 / 2 * gk rows 0 2 v + gk rows 1 2 w +
      Fi / 2 ^ 16 * (Real.pi / 2 - angle w u v) := by
  rcases lt_or_ge u 0.54 with hu | hu
  · have hv := uv.resolve_left (not_le.mpr hu)
    have hw := uw.resolve_left (not_le.mpr hu)
    exact combine1 (a1 := pnW) (a2 := pbS) (g := abS) (r1 := rW) (r2 := rS) (err := t1wssE) u0 u1 v0 v1 w0 w1
      (pnW_lo u0 hu) (pbS_lo hv v1) (abS_lo hw w1) (rW_near u0 hu) (rS_near hv v1) (by norm_num) (by norm_num) hc sup
      (box_pos t1wssC t1wssA rfl (by norm_num [t1wssP]; linarith) (by norm_num [t1wssP]; linarith) (by norm_num [t1wssP]; linarith)
        (by norm_num [t1wssP]; linarith) (by norm_num [t1wssP]; linarith) (by norm_num [t1wssP]; linarith)) (by norm_num [Fi, t1wssE])
  rcases lt_or_ge v 0.54 with hv | hv
  · have hw := vw.resolve_left (not_le.mpr hv)
    exact combine1 (a1 := pnS) (a2 := pbW) (g := abS) (r1 := rS) (r2 := rW) (err := t1swsE) u0 u1 v0 v1 w0 w1
      (pnS_lo hu u1) (pbW_lo v0 hv) (abS_lo hw w1) (rS_near hu u1) (rW_near v0 hv) (by norm_num) (by norm_num) hc sup
      (box_pos t1swsC t1swsA rfl (by norm_num [t1swsP]; linarith) (by norm_num [t1swsP]; linarith) (by norm_num [t1swsP]; linarith)
        (by norm_num [t1swsP]; linarith) (by norm_num [t1swsP]; linarith) (by norm_num [t1swsP]; linarith)) (by norm_num [Fi, t1swsE])
  rcases lt_or_ge w 0.54 with hw | hw
  · exact combine1 (a1 := pnS) (a2 := pbS) (g := abW) (r1 := rS) (r2 := rS) (err := t1sswE) u0 u1 v0 v1 w0 w1
      (pnS_lo hu u1) (pbS_lo hv v1) (abW_lo w0 hw) (rS_near hu u1) (rS_near hv v1) (by norm_num) (by norm_num) hc sup
      (box_pos t1sswC t1sswA rfl (by norm_num [t1sswP]; linarith) (by norm_num [t1sswP]; linarith) (by norm_num [t1sswP]; linarith)
        (by norm_num [t1sswP]; linarith) (by norm_num [t1sswP]; linarith) (by norm_num [t1sswP]; linarith)) (by norm_num [Fi, t1sswE])
  · exact combine1 (a1 := pnS) (a2 := pbS) (g := abS) (r1 := rS) (r2 := rS) (err := t1sssE) u0 u1 v0 v1 w0 w1
      (pnS_lo hu u1) (pbS_lo hv v1) (abS_lo hw w1) (rS_near hu u1) (rS_near hv v1) (by norm_num) (by norm_num) hc sup
      (box_pos t1sssC t1sssA rfl (by norm_num [t1sssP]; linarith) (by norm_num [t1sssP]; linarith) (by norm_num [t1sssP]; linarith)
        (by norm_num [t1sssP]; linarith) (by norm_num [t1sssP]; linarith) (by norm_num [t1sssP]; linarith)) (by norm_num [Fi, t1sssE])
end

end
end P24.Plan.Twin
