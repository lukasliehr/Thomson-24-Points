import P24.PlanDegFace

/-! The face inequality in all three cases (no weak side, weak side opposite to the vertex, weak spoke). -/

namespace P24.Plan.Deg
open CaseGeometry
noncomputable section
set_option maxRecDepth 10000

theorem cf_le {t : ℝ} (h1 : t < 0.811) : cf t ≤ 1.63 := by
  have c0 := cf_pos (show t < 1 by linarith)
  have c1 := cf_sq (show t < 1 by linarith)
  by_contra! b
  have : 1.63 ^ 2 < cf t ^ 2 := by gcongr
  nlinarith

/-- The charge of a weak spoke with product `u` in the face with the other products `v` (spoke), `w`. -/
def chi (u v w : ℝ) : ℝ := if u < 0.54 then ev ch u / 2 ^ 16 * (w + v - 1 - u) * (2 * (cf v * cf w)) else 0

theorem phi_range {u : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.54) : 0 ≤ ev ch u / 2 ^ 16 ∧ ev ch u / 2 ^ 16 ≤ 0.06 := by
  simp only [ch, ev_cons, ev_nil]; push_cast
  constructor <;> linarith

theorem charge_err {u v w : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811) :
    ev ch u / 2 ^ 16 * (w + v - 1 - u) * (2 * (ev ph v / 2 ^ 20 * (ev ph w / 2 ^ 20))) * ((1 - u ^ 2) * (1 - v ^ 2)) -
      0.12 * 523 / 2 ^ 20 ≤ chi u v w * ((1 - u ^ 2) * (1 - v ^ 2)) := by
  obtain ⟨p0, p1⟩ := phi_range u0 u1
  have nv := ph_near v0 v1
  have nw := ph_near w0 w1
  have cv := cf_le v1; have cw := cf_le w1
  have cv0 := cf_pos (show v < 1 by linarith); have cw0 := cf_pos (show w < 1 by linarith)
  have R0 : 0 ≤ (1 - u ^ 2) * (1 - v ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  have R1 : (1 - u ^ 2) * (1 - v ^ 2) ≤ 0.6 := by
    have a : 1 - u ^ 2 ≤ 0.84 := by nlinarith
    have b : 1 - v ^ 2 ≤ 0.71 := by nlinarith
    have b0 : 0 ≤ 1 - v ^ 2 := by nlinarith
    calc (1 - u ^ 2) * (1 - v ^ 2) ≤ 0.84 * 0.71 := by gcongr
      _ ≤ 0.6 := by norm_num
  rw [chi, if_pos u1]
  set φ := ev ch u / 2 ^ 16
  set R := (1 - u ^ 2) * (1 - v ^ 2)
  set x := cf v; set y := cf w; set p := ev ph v / 2 ^ 20; set q := ev ph w / 2 ^ 20
  set s := w + v - 1 - u
  have hs : |s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> (simp only [s]; linarith)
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
  have : |φ * s * (2 * (p * q - x * y)) * R| ≤ 0.12 * 523 / 2 ^ 20 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg R0, abs_two]
    calc φ * |s| * (2 * |p * q - x * y|) * R ≤ 0.06 * (1 / 2) * (2 * (3.27 * (523 / 2 ^ 20))) * 0.6 := by gcongr
      _ ≤ _ := by norm_num
  have := le_of_abs_le this
  linarith

section
variable {u v w : ℝ}

theorem low_sss (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    (Ai : ℝ) / 2 ^ 20 < 1 / 2 * gk rows 0 1 u + 1 / 2 * gk rows 0 1 v + gk rows 1 1 w + Fi / 2 ^ 16 * angle w u v + 0 := by
  refine combine (a1 := aS) (a2 := aS) (g := gS) (r1 := rS) (r2 := rS) (err := sssE) (e1 := 7) (e2 := 7) (K := 0) (δ := 0)
    (by linarith) u1 (by linarith) v1 (by linarith) w1 (aS_lo u0 u1) (aS_lo v0 v1) (gS_lo w0 w1) (by simpa using rS_near u0 u1)
    (by simpa using rS_near v0 v1) (by norm_num) (by norm_num) hc ?_ (by simp) (by norm_num [Fi, sssE])
  have := box_pos sssC sssA rfl (u := u) (v := v) (w := w) (by norm_num [sssP]; linarith) (by norm_num [sssP]; linarith)
    (by norm_num [sssP]; linarith) (by norm_num [sssP]; linarith) (by norm_num [sssP]; linarith) (by norm_num [sssP]; linarith)
  rw [mul_zero, add_zero]; exact this

theorem low_ssw (u0 : 0.54 ≤ u) (u1 : u < 0.811) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.54)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    (Ai : ℝ) / 2 ^ 20 < 1 / 2 * gk rows 0 1 u + 1 / 2 * gk rows 0 1 v + gk rows 1 1 w + Fi / 2 ^ 16 * angle w u v + 0 := by
  refine combine (a1 := aS) (a2 := aS) (g := gW) (r1 := rS) (r2 := rS) (err := sswE) (e1 := 7) (e2 := 7) (K := 0) (δ := 0)
    (by linarith) u1 (by linarith) v1 w0 (by linarith) (aS_lo u0 u1) (aS_lo v0 v1) (gW_lo w0 w1) (by simpa using rS_near u0 u1)
    (by simpa using rS_near v0 v1) (by norm_num) (by norm_num) hc ?_ (by simp) (by norm_num [Fi, sswE])
  have := box_pos sswC sswA rfl (u := u) (v := v) (w := w) (by norm_num [sswP]; linarith) (by norm_num [sswP]; linarith)
    (by norm_num [sswP]; linarith) (by norm_num [sswP]; linarith) (by norm_num [sswP]; linarith) (by norm_num [sswP]; linarith)
  rw [mul_zero, add_zero]; exact this

theorem low_wss (u0 : 0.4112 < u) (u1 : u < 0.54) (v0 : 0.54 ≤ v) (v1 : v < 0.811) (w0 : 0.54 ≤ w) (w1 : w < 0.811)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    (Ai : ℝ) / 2 ^ 20 < 1 / 2 * gk rows 0 1 u + 1 / 2 * gk rows 0 1 v + gk rows 1 1 w + Fi / 2 ^ 16 * angle w u v +
      chi u v w := by
  refine combine (a1 := aW) (a2 := aS) (g := gS) (r1 := rW) (r2 := rS) (err := wssE) (e1 := 2) (e2 := 7)
    (δ := 0.12 * 523 / 2 ^ 20)
    (by linarith) (by linarith) (by linarith) v1 (by linarith) w1 (aW_lo u0 u1) (aS_lo v0 v1) (gS_lo w0 w1)
    (by simpa using rW_near u0 u1) (by simpa using rS_near v0 v1) (by norm_num) (by norm_num) hc ?_
    (charge_err u0 u1 v0 v1 w0 w1) (by norm_num [Fi, wssE])
  have := box_pos wssC wssA rfl (u := u) (v := v) (w := w) (by norm_num [wssP]; linarith) (by norm_num [wssP]; linarith)
    (by norm_num [wssP]; linarith) (by norm_num [wssP]; linarith) (by norm_num [wssP]; linarith) (by norm_num [wssP]; linarith)
  rw [wssS, tEval_append, chgT_ev] at this
  exact this

/-- All cases. -/
theorem face_low (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811)
    (uv : 0.54 ≤ u ∨ 0.54 ≤ v) (uw : 0.54 ≤ u ∨ 0.54 ≤ w) (vw : 0.54 ≤ v ∨ 0.54 ≤ w)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    (Ai : ℝ) / 2 ^ 20 < 1 / 2 * gk rows 0 1 u + 1 / 2 * gk rows 0 1 v + gk rows 1 1 w + Fi / 2 ^ 16 * angle w u v +
      (chi u v w + chi v u w) := by
  rcases lt_or_ge u 0.54 with hu | hu
  · have hv := uv.resolve_left (not_le.mpr hu)
    have hw := uw.resolve_left (not_le.mpr hu)
    rw [show chi v u w = 0 from if_neg (not_lt.mpr hv), add_zero]
    exact low_wss u0 hu hv v1 hw w1 hc
  · rw [show chi u v w = 0 from if_neg (not_lt.mpr hu), zero_add]
    rcases lt_or_ge v 0.54 with hv | hv
    · have hw := vw.resolve_left (not_le.mpr hv)
      have s : (w - v * u) / Real.sqrt ((1 - v ^ 2) * (1 - u ^ 2)) = (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) := by
        rw [mul_comm v u, mul_comm (1 - v ^ 2)]
      have := low_wss v0 hv hu u1 hw w1 (s ▸ hc)
      rw [show angle w v u = angle w u v from congrArg Real.arccos s] at this
      linarith
    · rw [show chi v u w = 0 from if_neg (not_lt.mpr hv)]
      rcases lt_or_ge w 0.54 with hw | hw
      · exact low_ssw hu u1 hv v1 w0 hw hc
      · exact low_sss hu u1 hv v1 hw w1 hc
end

end
end P24.Plan.Deg
