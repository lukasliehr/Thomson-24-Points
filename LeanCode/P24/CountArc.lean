import P24.AreaTri

/-! # A lower bound for the area of a face that can be tested by a polynomial inequality -/

namespace P24.Count
open CaseGeometry
noncomputable section

theorem arc_a {x : ℝ} (hx : 0 ≤ x) : Real.sin x * Real.cos x * (1 + 2 / 3 * Real.sin x ^ 2 + 8 / 15 * Real.sin x ^ 4) ≤ x := by
  have d (y : ℝ) : HasDerivAt (fun y => y - Real.sin y * Real.cos y * (1 + 2 / 3 * Real.sin y ^ 2 + 8 / 15 * Real.sin y ^ 4)) (16 / 5 * Real.sin y ^ 6) y := by
    have s := Real.hasDerivAt_sin y
    have k := Real.hasDerivAt_cos y
    refine HasDerivAt.congr_deriv (f' := 1 - ((Real.cos y * Real.cos y + Real.sin y * -Real.sin y) * (1 + 2 / 3 * Real.sin y ^ 2 + 8 / 15 * Real.sin y ^ 4) +
      Real.sin y * Real.cos y * (0 + 2 / 3 * (((2:ℕ):ℝ) * Real.sin y ^ (2 - 1) * Real.cos y) + 8 / 15 * (((4:ℕ):ℝ) * Real.sin y ^ (4 - 1) * Real.cos y)))) ?_ ?_
    · exact (hasDerivAt_id y).sub ((s.mul k).mul (((hasDerivAt_const y (1:ℝ)).add ((s.pow 2).const_mul (2 / 3 : ℝ))).add ((s.pow 4).const_mul (8 / 15 : ℝ))))
    · have e : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
      push_cast
      linear_combination -(1 + 2 / 3 * Real.sin y ^ 2 + 8 / 15 * Real.sin y ^ 4 + (4 / 3 + 32 / 15 * Real.sin y ^ 2) * Real.sin y ^ 2) * e
  have m := monotone_of_deriv_nonneg (fun y => (d y).differentiableAt) (fun y => by rw [(d y).deriv]; positivity)
  have := m hx
  simp only [Real.sin_zero, zero_mul, sub_zero] at this
  linarith

theorem arc_b {x : ℝ} (hx : 0 ≤ x) : Real.sin x ^ 2 + Real.sin x ^ 4 / 3 + 8 / 45 * Real.sin x ^ 6 ≤ x ^ 2 := by
  have d (y : ℝ) : HasDerivAt (fun y => y ^ 2 - (Real.sin y ^ 2 + Real.sin y ^ 4 / 3 + 8 / 45 * Real.sin y ^ 6))
      (2 * (y - Real.sin y * Real.cos y * (1 + 2 / 3 * Real.sin y ^ 2 + 8 / 15 * Real.sin y ^ 4))) y := by
    have s := Real.hasDerivAt_sin y
    refine HasDerivAt.congr_deriv (f' := ((2:ℕ):ℝ) * y ^ (2 - 1) * 1 - (((2:ℕ):ℝ) * Real.sin y ^ (2 - 1) * Real.cos y + ((4:ℕ):ℝ) * Real.sin y ^ (4 - 1) * Real.cos y / 3 +
      8 / 45 * (((6:ℕ):ℝ) * Real.sin y ^ (6 - 1) * Real.cos y))) ?_ ?_
    · exact ((hasDerivAt_id y).pow 2).sub (((s.pow 2).add ((s.pow 4).div_const 3)).add ((s.pow 6).const_mul (8 / 45 : ℝ)))
    · push_cast; ring
  have m : MonotoneOn (fun y => y ^ 2 - (Real.sin y ^ 2 + Real.sin y ^ 4 / 3 + 8 / 45 * Real.sin y ^ 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [(d y).deriv]
        have := arc_a (interior_subset hy : (0:ℝ) ≤ y)
        linarith
  have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sin_zero] at this
  linarith

/-- `p ≤ Om` from a polynomial inequality (three terms of the series of `arcsin²`). -/
theorem om_lower {u v w p : ℝ} (hu : 0 < 1 + u) (hv : 0 < 1 + v) (hw : 0 < 1 + w) (g : 0 < gram3 u v w) (s : 0 < 1 + u + v + w)
    (k : 45 * p ^ 2 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 3 ≤
      4 * gram3 u v w * (45 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 2 + 15 * gram3 u v w * (2 * (1 + u) * (1 + v) * (1 + w)) + 8 * gram3 u v w ^ 2)) :
    p ≤ Area.Om u v w := by
  have D : 0 < 2 * (1 + u) * (1 + v) * (1 + w) := by positivity
  have e : (1 + u + v + w) ^ 2 + gram3 u v w = 2 * (1 + u) * (1 + v) * (1 + w) := by unfold gram3; ring
  rw [show Area.Om u v w = 2 * Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w)) from rfl]
  have r := Real.sq_sqrt g.le
  have r0 := Real.sqrt_pos.mpr g
  have t0 : 0 < Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w)) := Real.arctan_pos.mpr (div_pos r0 s)
  have x : Real.sin (Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w))) ^ 2 = gram3 u v w / (2 * (1 + u) * (1 + v) * (1 + w)) := by
    have c := Real.cos_sq_arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w))
    have o := Real.sin_sq_add_cos_sq (Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w)))
    have c' : Real.cos (Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w))) ^ 2 = (1 + u + v + w) ^ 2 / (2 * (1 + u) * (1 + v) * (1 + w)) := by
      rw [c, div_pow, r, ← e]; field_simp
    rw [c'] at o
    rw [eq_sub_of_add_eq o, ← e]
    have : (1 + u + v + w) ^ 2 + gram3 u v w ≠ 0 := by rw [e]; exact D.ne'
    field_simp; ring
  have b := arc_b t0.le
  generalize Real.arctan (Real.sqrt (gram3 u v w) / (1 + u + v + w)) = θ at *
  rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, show Real.sin θ ^ 6 = (Real.sin θ ^ 2) ^ 3 by ring, x] at b
  generalize gram3 u v w = G at *
  generalize 2 * (1 + u) * (1 + v) * (1 + w) = E at *
  refine le_of_not_gt fun lt => ?_
  have q : p ^ 2 ≤ 4 * (G / E + (G / E) ^ 2 / 3 + 8 / 45 * (G / E) ^ 3) := by
    rw [show 4 * (G / E + (G / E) ^ 2 / 3 + 8 / 45 * (G / E) ^ 3) = 4 * G * (45 * E ^ 2 + 15 * G * E + 8 * G ^ 2) / (45 * E ^ 3) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    linarith
  nlinarith
end
end P24.Count
