import P24.PlanTwinCheck
import P24.PlanSector

/-! The inequalities for the faces at two adjacent vertices of degree 4, with the angles (A19, C11). -/

namespace P24.Plan.Twin
open CaseGeometry
noncomputable section
set_option maxRecDepth 10000

theorem scal_lo {a b : ℕ} {c : ℤ} {t : ℝ} (t1 : t < 1)
    (k : 0 < ev (belowP (add (hp rows a b) [c * 2 ^ 29]) (2 ^ 53)) t) : (c : ℝ) / 2 ^ 24 < gk rows a b t := by
  have h := below_sound (by norm_num) t1 k
  rw [ev_add, ev_cons, ev_nil] at h
  push_cast at h
  unfold gk; linarith

theorem min_lo {a b : ℕ} {p : Poly} {s : ℤ} {t : ℝ} (t1 : t < 1)
    (k : 0 < ev (belowP (add (hp rows a b) (smul s p)) (2 ^ 53)) t) : s * ev p t / 2 ^ 53 < gk rows a b t := by
  have h := below_sound (by norm_num) t1 k
  rw [ev_add, ev_smul] at h
  push_cast at h
  unfold gk; linarith

section
variable {t : ℝ}

theorem PB_lo (h0 : -1 ≤ t) (h1 : t < 0.54) : (cPB : ℝ) / 2 ^ 24 < gk rows 0 2 t :=
  scal_lo (by linarith) (uni_sound PB (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem AA_lo (h0 : -1 ≤ t) (h1 : t < 0.54) : (cAA : ℝ) / 2 ^ 24 < gk rows 1 1 t :=
  scal_lo (by linarith) (uni_sound AA (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem BB_lo (h0 : -1 ≤ t) (h1 : t < 0.811) : (cBB : ℝ) / 2 ^ 24 < gk rows 2 2 t :=
  scal_lo (by linarith) (uni_sound BB (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem PO_lo (h0 : -1 ≤ t) (h1 : t < 0.54) : (cPO : ℝ) / 2 ^ 24 < gk rows 0 3 t :=
  scal_lo (by linarith) (uni_sound PO (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem AO_lo (h0 : -1 ≤ t) (h1 : t < 0.811) : (cAO : ℝ) / 2 ^ 24 < gk rows 1 3 t :=
  scal_lo (by linarith) (uni_sound AO (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem BO_lo (h0 : -1 ≤ t) (h1 : t < 0.811) : (cBO : ℝ) / 2 ^ 24 < gk rows 2 3 t :=
  scal_lo (by linarith) (uni_sound BO (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem OO_lo (h0 : -1 ≤ t) (h1 : t < 0.811) : (cOO : ℝ) / 2 ^ 24 < gk rows 3 3 t :=
  scal_lo (by linarith) (uni_sound OO (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))

theorem paS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev paS t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t + ev sp t / 2 ^ 26 := by
  have := min_lo (by linarith) (uni_sound paSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  rw [ev_sub] at this
  push_cast at this; linarith
theorem pnS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev pnS t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t - ev sp t / 2 ^ 26 := by
  have := min_lo (by linarith) (uni_sound pnSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  rw [ev_sub, ev_smul] at this
  push_cast at this; linarith
theorem pbS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev pbS t / 2 ^ 26 < 1 / 2 * gk rows 0 2 t := by
  have := min_lo (by linarith) (uni_sound pbSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem ppS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev ppS t / 2 ^ 26 < 1 / 2 * gk rows 0 0 t := by
  have := min_lo (by linarith) (uni_sound ppSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem abS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev abS t / 2 ^ 26 < gk rows 1 2 t := by
  have := min_lo (by linarith) (uni_sound abSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem paW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev paW t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t + ev sp t / 2 ^ 26 := by
  have := min_lo (by linarith) (uni_sound paWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  rw [ev_sub] at this
  push_cast at this; linarith
theorem pnW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev pnW t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t - ev sp t / 2 ^ 26 := by
  have := min_lo (by linarith) (uni_sound pnWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  rw [ev_sub, ev_smul] at this
  push_cast at this; linarith
theorem pbW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev pbW t / 2 ^ 26 < 1 / 2 * gk rows 0 2 t := by
  have := min_lo (by linarith) (uni_sound pbWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem ppW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev ppW t / 2 ^ 26 < 1 / 2 * gk rows 0 0 t := by
  have := min_lo (by linarith) (uni_sound ppWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem abW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev abW t / 2 ^ 26 < gk rows 1 2 t := by
  have := min_lo (by linarith) (uni_sound abWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem rS_near (h0 : 0.54 ≤ t) (h1 : t < 0.811) : |Real.sqrt (1 - t ^ 2) - ev rS t / 2 ^ 20| ≤ ((7 : ℤ) : ℝ) / 2 ^ 20 := by
  have b0 : (35389:ℝ) / 2 ^ 16 ≤ t := by norm_num; linarith
  have b1 : t ≤ (53150:ℝ) / 2 ^ 16 := by norm_num; linarith
  exact roots_sound (uni_sound rS1 (t := t) (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
    (uni_sound rS2 (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
    (uni_sound rS3 (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
theorem rW_near (h0 : 0.4112 < t) (h1 : t < 0.54) : |Real.sqrt (1 - t ^ 2) - ev rW t / 2 ^ 20| ≤ ((2 : ℤ) : ℝ) / 2 ^ 20 :=
  roots_sound (uni_sound rW1 (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound rW2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound rW3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
end

theorem Q_hi {c : ℝ} (h0 : -(1 / 2) ≤ c) (h1 : c ≤ 0.9) : ev Q c / 2 ^ 16 ≤ Real.pi / 2 - Real.arccos c := by
  have := asin_sound (by norm_num) (uni_sound Q1 (t := c) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound Q2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound Q3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem R_hi {c : ℝ} (h0 : -(1 / 2) ≤ c) (h1 : c ≤ 0.9) : ev R c / 2 ^ 16 ≤ Real.pi / 2 - Real.arccos c := by
  have := asin_sound (by norm_num) (uni_sound R1 (t := c) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound R2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound R3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith

theorem t0T_ev (a1 a2 g r1 r2 r3 : Poly) (C F q0 q1 q2 err : ℤ) (u v w : ℝ) : tEval (t0T a1 a2 g r1 r2 r3 C F q0 q1 q2 err) u v w =
    2 ^ 72 * (((ev a1 u + ev a2 v + ev g w) / 2 ^ 26 + 2 * (F * q0 / 2 ^ 32) - C / 2 ^ 20) * ((1 - u ^ 2) * (1 - w ^ 2) * (1 - v ^ 2)) +
      F * q1 / 2 ^ 32 * (v - u * w) * (ev r1 u / 2 ^ 20 * (ev r3 w / 2 ^ 20)) * (1 - v ^ 2) +
      F * q1 / 2 ^ 32 * (u - v * w) * (ev r2 v / 2 ^ 20 * (ev r3 w / 2 ^ 20)) * (1 - u ^ 2) +
      F * q2 / 2 ^ 32 * (v - u * w) ^ 2 * (1 - v ^ 2) + F * q2 / 2 ^ 32 * (u - v * w) ^ 2 * (1 - u ^ 2)) - err := by
  simp only [t0T, tEval, ev_mul, ev_smul, ev_add, ev_cons, ev_nil]
  push_cast; ring

theorem supT_ev (a b : Poly) (u v w : ℝ) : tEval (supT a b) u v w =
    -(2 ^ 46 * (ev a u * ev b v) * (2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 14112 * ((1 - u) * (1 - v) * (1 - w)))) := by
  simp only [supT, tEval, ev_mul, ev_smul, ev_cons, ev_nil]
  push_cast; ring

theorem t1T_ev (a1 a2 g r1 r2 : Poly) (C F q0 q1 q2 err m0 m1 m2 : ℤ) (u v w : ℝ) :
    tEval (t1T a1 a2 g r1 r2 C F q0 q1 q2 err m0 m1 m2) u v w =
    2 ^ 72 * (((ev a1 u + ev a2 v + ev g w) / 2 ^ 26 + F * q0 / 2 ^ 32 - C / 2 ^ 20) * ((1 - u ^ 2) * (1 - v ^ 2)) +
      F * q1 / 2 ^ 32 * (w - u * v) * (ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)) + F * q2 / 2 ^ 32 * (w - u * v) ^ 2) - err -
    2 ^ 46 * ((m0 + m1 * u + m2 * v) * ((1 - u ^ 2) * (1 - v ^ 2)) *
      (2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) - 14112 * ((1 - u) * (1 - v) * (1 - w)))) := by
  rw [t1T, tEval_append, tEval_append, supT_ev, supT_ev]
  simp only [tEval, ev_mul, ev_smul, ev_add, ev_cons, ev_nil]
  push_cast; ring

theorem diff_small {u v w : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w)
    (w1 : w < 0.811) : |w - u * v| ≤ 3 / 4 := by
  have m0 : 0.1 < u * v := by nlinarith
  have m1 : u * v ≤ 0.811 * 0.811 := by gcongr
  rw [abs_le]; constructor <;> linarith

/-- One corner: the quadratic bound of the angle with polynomials for the square roots. `q` are the numbers of the bound. -/
theorem corner {q0 q1 q2 F u v w θ : ℝ} {r1 r2 : Poly} {e1 e2 : ℤ} (F0 : 0 ≤ F) (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (ang : q0 + q1 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) +
      q2 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) ^ 2 ≤ θ) :
    F * q0 * ((1 - u ^ 2) * (1 - v ^ 2)) + F * q1 * (w - u * v) * (ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)) +
      F * q2 * (w - u * v) ^ 2 - |F * q1| * (3 / 4) * ((e1 + e2) / 2 ^ 20) ≤ F * θ * ((1 - u ^ 2) * (1 - v ^ 2)) := by
  have a : 0 < 1 - u ^ 2 := by nlinarith
  have b : 0 < 1 - v ^ 2 := by nlinarith
  have hR := mul_pos a b
  have quad := angle_quad (u := u) (v := v) (w := w) (q0 := q0) (q1 := q1) (q2 := q2) (by linarith) (by linarith) rfl
  have hx1 : Real.sqrt (1 - u ^ 2) ≤ 0.9116 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [u0, v0]
  have hx2 : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [u0, v0]
  have hx0 : 0.5 ≤ Real.sqrt (1 - u ^ 2) := by apply Real.le_sqrt_of_sq_le; nlinarith only [u0, u1]
  have e1r : (0:ℝ) ≤ e1 := by exact_mod_cast e10
  have e1s : (e1:ℝ) ≤ 7 := by exact_mod_cast e11
  have n1' := abs_le.mp n1
  have near := mul_near (Real.sqrt_nonneg _) hx2 (y1 := ev r1 u / 2 ^ 20) (by linarith [n1'.2]) (by linarith [n1'.1]) n1 n2
  have er := root_err (k := F * q1) (diff_small u0 u1 v0 v1 w0 w1) near
  rw [← add_div] at er
  have m : F * ((q0 + q1 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) +
      q2 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) ^ 2) * ((1 - u ^ 2) * (1 - v ^ 2))) ≤
      F * (θ * ((1 - u ^ 2) * (1 - v ^ 2))) := by gcongr
  rw [quad] at m
  linarith

end
end P24.Plan.Twin
