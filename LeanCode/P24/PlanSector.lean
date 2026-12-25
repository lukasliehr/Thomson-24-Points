import P24.PlanPoly
import P24.PlanTrig
import P24.Mask

/-! Real estimates for a face with the angle at one vertex: from the polynomial to the true terms. -/

namespace P24.Plan
open CaseGeometry
noncomputable section

theorem tEval_append (s t : Terms) (u v w : ℝ) : tEval (s ++ t) u v w = tEval s u v w + tEval t u v w := by
  induction s with
  | nil => simp [tEval]
  | cons a s ih => obtain ⟨a, b, c⟩ := a; rw [List.cons_append, tEval, tEval, ih]; ring

theorem mul_near {x1 x2 y1 y2 d1 d2 : ℝ} (x20 : 0 ≤ x2) (x21 : x2 ≤ 1) (y0 : 0 ≤ y1) (y11 : y1 ≤ 1)
    (h1 : |x1 - y1| ≤ d1) (h2 : |x2 - y2| ≤ d2) : |x1 * x2 - y1 * y2| ≤ d1 + d2 := by
  have e : x1 * x2 - y1 * y2 = (x1 - y1) * x2 + y1 * (x2 - y2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg x20, abs_of_nonneg y0]
  nlinarith [abs_nonneg (x1 - y1), abs_nonneg (x2 - y2)]

/-- `ang u v w` is the angle term with the cosine `(w - u v) / (√(1 - u²) √(1 - v²))`. -/
theorem angle_quad {u v w q0 q1 q2 : ℝ} (hu : u ^ 2 < 1) (hv : v ^ 2 < 1) {c : ℝ}
    (hc : c = (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))) :
    (q0 + q1 * c + q2 * c ^ 2) * ((1 - u ^ 2) * (1 - v ^ 2)) = q0 * ((1 - u ^ 2) * (1 - v ^ 2)) +
      q1 * (w - u * v) * (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)) + q2 * (w - u * v) ^ 2 := by
  have a : 0 < 1 - u ^ 2 := by linarith
  have b : 0 < 1 - v ^ 2 := by linarith
  have s := Real.sqrt_pos.mpr (mul_pos a b)
  have sq := Real.sq_sqrt (mul_pos a b).le
  have cs : c * Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) = w - u * v := by rw [hc]; field_simp
  rw [← Real.sqrt_mul a.le]
  set S := Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2))
  rw [← sq, ← cs]; ring

/-- The error of the square roots: replaces `√ √` by polynomials in a linear term. -/
theorem root_err {k s x y d : ℝ} (hs : |s| ≤ 3 / 4) (h : |x - y| ≤ d) : k * s * y - |k| * (3 / 4) * d ≤ k * s * x := by
  have : |k * s * (x - y)| ≤ |k| * (3 / 4) * d := by
    rw [abs_mul, abs_mul]
    have := abs_nonneg k
    have := abs_nonneg s
    have := abs_nonneg (x - y)
    gcongr
  have := neg_le_of_abs_le this
  linarith

theorem cos_top {u v w : ℝ} (u0 : 0.4112 < u) (u1 : u < 0.811) (v0 : 0.4112 < v) (v1 : v < 0.811) (w1 : w < 0.811) :
    (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) ≤ 0.9 := by
  have a : 0 < 1 - u ^ 2 := by nlinarith
  have b : 0 < 1 - v ^ 2 := by nlinarith
  rcases le_total (w - u * v) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans (by norm_num)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos a b)), show (0.9:ℝ) = Real.sqrt (0.9 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have p : 0 < 0.811 - u * v := by nlinarith
  have key : (0.811 - u * v) ^ 2 ≤ 0.9 ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2)) := by
    have d1 : (u - v) ^ 2 ≤ 0.3998 ^ 2 := by apply sq_le_sq'; all_goals linarith
    have g : 0 ≤ (0.657721 - u ^ 2) * (0.657721 - v ^ 2) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    have m0 : 0 < u * v := by nlinarith
    have m1 : u * v ≤ 0.6578 := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m, m = u * v := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = u ^ 2 + v ^ 2 := ⟨_, rfl⟩
    have d1' : s - 2 * m ≤ 0.3998 ^ 2 := by rw [hs, hm]; linarith
    have g' : 0.657721 * s ≤ 0.657721 ^ 2 + m ^ 2 := by rw [hs, hm]; linarith
    have goal : (0.811 - m) ^ 2 ≤ 0.9 ^ 2 * (1 - s + m ^ 2) := by
      rw [← hm] at m0 m1
      rcases le_total m 0.3302 with h | h
      · have : m ^ 2 ≤ 0.3302 ^ 2 := pow_le_pow_left₀ m0.le h 2
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr m1)]
    rw [hs, hm] at goal
    linarith
  exact le_trans (by gcongr) key

end
end P24.Plan
