import P24.PlanDegCheck
import P24.PlanSector

/-! The inequality for one face at a vertex of degree at least 8, with the angle and the charge of a weak spoke
(A18, C10). -/

namespace P24.Plan.Deg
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

theorem B_lo {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0.54) : (cB : ℝ) / 2 ^ 24 < gk rows 0 2 t :=
  scal_lo (by linarith) (uni_sound B (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem C_lo {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0.54) : (cC : ℝ) / 2 ^ 24 < gk rows 1 1 t :=
  scal_lo (by linarith) (uni_sound C (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem D_lo {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0.811) : (cD : ℝ) / 2 ^ 24 < gk rows 1 2 t :=
  scal_lo (by linarith) (uni_sound D (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
theorem E_lo {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0.811) : (cE : ℝ) / 2 ^ 24 < gk rows 2 2 t :=
  scal_lo (by linarith) (uni_sound E (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))

section
variable {t : ℝ}
theorem aS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev aS t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t := by
  have := min_lo (by linarith) (uni_sound aSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem aW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev aW t / 2 ^ 26 < 1 / 2 * gk rows 0 1 t := by
  have := min_lo (by linarith) (uni_sound aWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem gS_lo (h0 : 0.54 ≤ t) (h1 : t < 0.811) : ev gS t / 2 ^ 26 < gk rows 1 1 t := by
  have := min_lo (by linarith) (uni_sound gSk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith
theorem gW_lo (h0 : 0.4112 < t) (h1 : t < 0.54) : ev gW t / 2 ^ 26 < gk rows 1 1 t := by
  have := min_lo (by linarith) (uni_sound gWk (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  push_cast at this; linarith

theorem rS_near (h0 : 0.54 ≤ t) (h1 : t < 0.811) : |Real.sqrt (1 - t ^ 2) - ev rS t / 2 ^ 20| ≤ 7 / 2 ^ 20 := by
  have b0 : (35389:ℝ) / 2 ^ 16 ≤ t := by norm_num; linarith
  have b1 : t ≤ (53150:ℝ) / 2 ^ 16 := by norm_num; linarith
  have := roots_sound (uni_sound rS1 (t := t) (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
    (uni_sound rS2 (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
    (uni_sound rS3 (by norm_num at *; linarith) (by norm_num [CAP.UniPos.lastCut] at *; linarith))
  simpa using this
theorem rW_near (h0 : 0.4112 < t) (h1 : t < 0.54) : |Real.sqrt (1 - t ^ 2) - ev rW t / 2 ^ 20| ≤ 2 / 2 ^ 20 := by
  have := roots_sound (uni_sound rW1 (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound rW2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound rW3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  simpa using this
theorem ph_near (h0 : 0.54 ≤ t) (h1 : t < 0.811) : |cf t - ev ph t / 2 ^ 20| ≤ 523 / 2 ^ 20 := by
  have := pot_sound (by linarith) (uni_sound ph1 (t := t) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound ph2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound ph3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  simpa using this
end

theorem Q_lo {c : ℝ} (h0 : -(1 / 2) ≤ c) (h1 : c ≤ 0.9) : ev Q c / 2 ^ 16 ≤ Real.arccos c := by
  have := acos_sound (by norm_num) (uni_sound Q1 (t := c) (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound Q2 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
    (uni_sound Q3 (by norm_num; linarith) (by norm_num [CAP.UniPos.lastCut]; linarith))
  exact_mod_cast this

theorem secT_ev (a1 a2 g r1 r2 : Poly) (A F t0 t1 t2 err : ℤ) (u v w : ℝ) : tEval (secT a1 a2 g r1 r2 A F t0 t1 t2 err) u v w =
    2 ^ 72 * (((ev a1 u + ev a2 v + ev g w) / 2 ^ 26 + F * t0 / 2 ^ 32 - A / 2 ^ 20) * ((1 - u ^ 2) * (1 - v ^ 2)) +
      F * t1 / 2 ^ 32 * (w - u * v) * (ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)) + F * t2 / 2 ^ 32 * (w - u * v) ^ 2) - err := by
  simp only [secT, tEval, ev_mul, ev_smul, ev_add, ev_cons, ev_nil]
  push_cast; ring

theorem chgT_ev (m p : Poly) (u v w : ℝ) : tEval (chgT m p) u v w =
    2 ^ 72 * (ev m u / 2 ^ 16 * (w + v - 1 - u) * (2 * (ev p v / 2 ^ 20 * (ev p w / 2 ^ 20))) * ((1 - u ^ 2) * (1 - v ^ 2))) := by
  simp only [chgT, tEval, ev_mul, ev_smul, ev_cons, ev_nil]
  push_cast; ring

theorem diff_small {u v w : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w0 : 0.4112 < w)
    (w1 : w < 0.811) : |w - u * v| ≤ 3 / 4 := by
  have m0 : 0.1 < u * v := by nlinarith
  have m1 : u * v ≤ 0.811 * 0.811 := by gcongr
  rw [abs_le]; constructor <;> linarith

/-- From the polynomial inequality to the face inequality. -/
theorem combine {a1 a2 g r1 r2 : Poly} {err e1 e2 : ℤ} {u v w G1 G2 G3 ch K δ : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v)
    (v1 : v < 0.811) (w0 : 0.4112 < w) (w1 : w < 0.811) (g1 : ev a1 u / 2 ^ 26 < G1) (g2 : ev a2 v / 2 ^ 26 < G2)
    (g3 : ev g w / 2 ^ 26 < G3) (n1 : |Real.sqrt (1 - u ^ 2) - ev r1 u / 2 ^ 20| ≤ (e1 : ℝ) / 2 ^ 20)
    (n2 : |Real.sqrt (1 - v ^ 2) - ev r2 v / 2 ^ 20| ≤ (e2 : ℝ) / 2 ^ 20) (e10 : 0 ≤ e1) (e11 : e1 ≤ 7)
    (hc : -(1 / 2) ≤ (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)))
    (pos : 0 < tEval (secT a1 a2 g r1 r2 Ai Fi (nth Q 0) (nth Q 1) (nth Q 2) err) u v w + 2 ^ 72 * K)
    (cK : K - δ ≤ ch * ((1 - u ^ 2) * (1 - v ^ 2)))
    (he : (Fi * 9854 : ℝ) / 2 ^ 32 * (3 / 4) * ((e1 + e2) / 2 ^ 20) + δ ≤ err / 2 ^ 72) :
    (Ai : ℝ) / 2 ^ 20 < G1 + G2 + G3 + Fi / 2 ^ 16 * angle w u v + ch := by
  have a : 0 < 1 - u ^ 2 := by nlinarith
  have b : 0 < 1 - v ^ 2 := by nlinarith
  have hR := mul_pos a b
  have ang := Q_lo hc (cos_top u0 u1 v0 v1 w1)
  have quad := angle_quad (u := u) (v := v) (w := w) (q0 := 89003 / 2 ^ 16) (q1 := -9854 / 2 ^ 16) (q2 := -62441 / 2 ^ 16) (by linarith) (by linarith) rfl
  have qe : ev Q ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) / 2 ^ 16 = 89003 / 2 ^ 16 +
      -9854 / 2 ^ 16 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) +
      -62441 / 2 ^ 16 * ((w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) ^ 2 := by
    simp only [Q, ev_cons, ev_nil]; push_cast; ring
  rw [qe] at ang
  change _ ≤ angle w u v at ang
  set θ := angle w u v
  have F0 : (0:ℝ) < Fi := by norm_num [Fi]
  have hx1 : Real.sqrt (1 - u ^ 2) ≤ 0.9116 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [u0, v0]
  have hx2 : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [u0, v0]
  have hx0 : 0.5 ≤ Real.sqrt (1 - u ^ 2) := by apply Real.le_sqrt_of_sq_le; nlinarith only [u0, u1]
  have e1r : (0:ℝ) ≤ e1 := by exact_mod_cast e10
  have e1s : (e1:ℝ) ≤ 7 := by exact_mod_cast e11
  have n1' := abs_le.mp n1
  have near := mul_near (Real.sqrt_nonneg _) hx2 (y1 := ev r1 u / 2 ^ 20) (by linarith [n1'.2]) (by linarith [n1'.1]) n1 n2
  have hs := diff_small u0 u1 v0 v1 w0 w1
  have er := root_err (k := (Fi : ℝ) * -9854 / 2 ^ 32) hs near
  have abk : |(Fi : ℝ) * -9854 / 2 ^ 32| = (Fi * 9854 : ℝ) / 2 ^ 32 := by
    rw [show (Fi : ℝ) * -9854 / 2 ^ 32 = -((Fi * 9854 : ℝ) / 2 ^ 32) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [abk, ← add_div] at er
  rw [secT_ev] at pos
  have q0 : nth Q 0 = 89003 := rfl
  have q1 : nth Q 1 = -9854 := rfl
  have q2 : nth Q 2 = -62441 := rfl
  rw [q0, q1, q2] at pos
  push_cast at pos
  set R := (1 - u ^ 2) * (1 - v ^ 2)
  set X := Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)
  set Yr := ev r1 u / 2 ^ 20 * (ev r2 v / 2 ^ 20)
  have t1 : (Fi : ℝ) / 2 ^ 16 * (89003 / 2 ^ 16 * R + -9854 / 2 ^ 16 * (w - u * v) * X + -62441 / 2 ^ 16 * (w - u * v) ^ 2) ≤
      Fi / 2 ^ 16 * θ * R := by
    rw [← quad, ← mul_assoc]
    gcongr
  have t2 : (ev a1 u + ev a2 v + ev g w) / 2 ^ 26 * R ≤ (G1 + G2 + G3) * R := by
    apply mul_le_mul_of_nonneg_right _ hR.le; linarith
  refine lt_of_mul_lt_mul_right ?_ hR.le
  have p2 : 0 < ((ev a1 u + ev a2 v + ev g w) / 2 ^ 26 + Fi * 89003 / 2 ^ 32 - Ai / 2 ^ 20) * R +
      Fi * -9854 / 2 ^ 32 * (w - u * v) * Yr + Fi * -62441 / 2 ^ 32 * (w - u * v) ^ 2 + K - err / 2 ^ 72 := by
    linarith
  linarith

end
end P24.Plan.Deg
