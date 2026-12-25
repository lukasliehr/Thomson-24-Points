import P24.RefForce
import P24.RefScalar

/-! The estimate of one pair: energy and force terms together are at least the pair polynomial. -/

namespace P24.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The estimate in numbers: `u`, `r` are the chords, `t` is the length of the difference of the displacements. -/
theorem pair_real {s D1 D2 A B C u r t z w : ℝ} (u0 : 0 < u) (r0 : 0 ≤ r) (t0 : 0 ≤ t) (u2 : u ^ 2 = 2 - 2 * s)
    (r2 : r ^ 2 = 2 - 2 * (s + A + B + C)) (t2 : t ^ 2 = D1 + D2 - 2 * C) (tri : u ≤ r + t)
    (hz : z * (2 - 2 * s) = A + B + s * (D1 + D2) / 2) (hw : w * (2 - 2 * s) = C - s * ((D1 + D2) / 2))
    (s0 : -1 ≤ s) (s1 : s < 7424 / 10000) (s2 : s < 2364 / 10000 ∨ 409 / 1000 < s) (r3 : 378 / 1000 ≤ r ^ 2)
    (hA : (A + s * D1 / 2) ^ 2 ≤ (1 - s ^ 2) * D1) (hB : (B + s * D2 / 2) ^ 2 ≤ (1 - s ^ 2) * D2)
    (hC : -(D1 + D2) ≤ 2 * C) (hm : D1 + D2 ≤ 16 / 117) :
    u⁻¹ * pairP z w ((D1 + D2) / 2) ≤ (1 + 2 * (7 / 32)) * (r⁻¹ - u⁻¹) +
      (1 + 7 / 32) * (u⁻¹ ^ 3 * (u ^ 2 / 4 * (D1 + D2) + (-(D1 + D2) / 2 - A - B))) -
      7 / 32 * (r⁻¹ ^ 3 * (r ^ 2 / 4 * (D1 + D2) - ((D1 + D2) / 2 - A - B - 2 * C))) := by
  have hC' : 2 * C ≤ D1 + D2 := by linarith [sq_nonneg t]
  obtain ⟨a, ha⟩ : ∃ a, a = (D1 + D2) / 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by linarith
  have a1 : a ≤ 8 / 117 := by linarith
  have rp : 0 < r := by
    rcases r0.eq_or_lt with h | h
    · rw [← h] at r3; norm_num at r3
    · exact h
  have q : (0 : ℝ) < 2 - 2 * s := by linarith
  -- the ranges
  have w1 : w ≤ 342 / 10000 := by
    refine le_of_mul_le_mul_right ?_ q
    rw [hw, ← ha]; linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ 1 - s by linarith)]
  have sa : (1 + s) * a ≤ (1 + s) * (8 / 117) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have w0 : -(2315 / 10000) ≤ w := by
    refine le_of_mul_le_mul_right ?_ q
    rw [hw, ← ha]; linarith
  have z0 : -(6805 / 10000) ≤ z := by
    refine le_of_mul_le_mul_right ?_ q
    rw [hz]
    have k : (A + B + s * (D1 + D2) / 2) ^ 2 ≤ 2 * (1 - s ^ 2) * (D1 + D2) := by
      linarith [sq_nonneg ((A + s * D1 / 2) - (B + s * D2 / 2))]
    have m : 2 * (1 - s ^ 2) * (D1 + D2) ≤ (6805 / 10000 * (2 - 2 * s)) ^ 2 := by
      have : 0 ≤ (1 - s) * (4 * (6805 / 10000) ^ 2 * (1 - s) - 4 * ((1 + s) * a)) :=
        mul_nonneg (by linarith) (by linarith)
      rw [ha] at this
      exact le_of_sub_nonneg (this.trans_eq (by ring))
    have := (abs_le_of_sq_le_sq' (k.trans m) (by linarith)).1
    linarith
  have v0 : 5655 / 10000 ≤ r * u⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ u0]
    rcases s2 with h | h
    · have : t ≤ 4345 / 10000 * u := by
        refine (sq_le_sq₀ t0 (by positivity)).mp ?_
        rw [mul_pow, u2, t2]; linarith
      linarith
    · refine (sq_le_sq₀ (by positivity) r0).mp ?_
      rw [mul_pow, u2]; linarith
  have ve : (r * u⁻¹) ^ 2 = 1 - 2 * (z + w) := by
    rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), u2, r2]
    linear_combination 2 * hz + 2 * hw
  have P := mul_le_mul_of_nonneg_left (pair_scalar v0 w0 w1 z0 ve a0) (inv_pos.mpr u0).le
  have e1 : u ^ 2 / 4 * (D1 + D2) + (-(D1 + D2) / 2 - A - B) = -(z * u ^ 2) := by
    rw [u2]; linear_combination hz
  have e2 : r ^ 2 / 4 * (D1 + D2) - ((D1 + D2) / 2 - A - B - 2 * C) = u ^ 2 * (z + 2 * w - a * (z + w)) := by
    rw [u2, r2, ha]
    linear_combination (-1 + (D1 + D2) / 2) * hz + (-2 + (D1 + D2) / 2) * hw
  rw [e1, e2, ← ha]
  refine P.trans (le_of_eq ?_)
  rw [mul_inv, inv_inv]
  have hu : u⁻¹ * u = 1 := inv_mul_cancel₀ u0.ne'
  generalize u⁻¹ = U at *
  generalize r⁻¹ = R
  linear_combination (23 / 16 * R + 39 / 32 * z * U * (U * u + 1) -
    7 / 32 * R ^ 3 * u ^ 2 * (z + 2 * w - a * (z + w))) * hu

theorem lin_bound {x y d : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {s : ℝ} (hs : ⟪x, y⟫ = s) :
    (⟪y, d⟫ - s * ⟪x, d⟫) ^ 2 ≤ (1 - s ^ 2) * ‖d‖ ^ 2 := by
  have e : ⟪y - s • x, d⟫ = ⟪y, d⟫ - s * ⟪x, d⟫ := by rw [inner_sub_left, real_inner_smul_left]
  have n : ‖y - s • x‖ ^ 2 = 1 - s ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hs, hx, hy, Real.norm_eq_abs, mul_one,
      sq_abs]; ring
  rw [← e, ← n, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem pair_est {x1 x2 z1 z2 : V} (h1 : ‖x1‖ = 1) (h2 : ‖x2‖ = 1) (k1 : ‖z1‖ = 1) (k2 : ‖z2‖ = 1) {s : ℝ}
    (hs : ⟪x1, x2⟫ = s) (s1 : s < 7424 / 10000) (s2 : s < 2364 / 10000 ∨ 409 / 1000 < s) (hz : ⟪z1, z2⟫ ≤ 0.811)
    (hm : ‖z1 - x1‖ ^ 2 + ‖z2 - x2‖ ^ 2 ≤ 16 / 117) :
    (Real.sqrt (2 - 2 * s))⁻¹ * pairP
        ((2 - 2 * s)⁻¹ * (⟪x2, z1 - x1⟫ + ⟪x1, z2 - x2⟫ - s * (⟪x1, z1 - x1⟫ + ⟪x2, z2 - x2⟫)))
        ((2 - 2 * s)⁻¹ * (⟪z1 - x1, z2 - x2⟫ - s * ((‖z1 - x1‖ ^ 2 + ‖z2 - x2‖ ^ 2) / 2)))
        ((‖z1 - x1‖ ^ 2 + ‖z2 - x2‖ ^ 2) / 2) ≤
      (1 + 2 * (7 / 32)) * (‖z1 - z2‖⁻¹ - ‖x1 - x2‖⁻¹) +
      (1 + 7 / 32) * ((‖x1 - x2‖⁻¹) ^ 3 * (‖x1 - x2‖ ^ 2 / 4 * (‖z1 - x1‖ ^ 2 + ‖z2 - x2‖ ^ 2) +
        ⟪x1 - x2, (z1 - x1) - (z2 - x2)⟫)) -
      7 / 32 * ((‖z1 - z2‖⁻¹) ^ 3 * (‖z1 - z2‖ ^ 2 / 4 * (‖z1 - x1‖ ^ 2 + ‖z2 - x2‖ ^ 2) -
        ⟪z1 - z2, (z1 - x1) - (z2 - x2)⟫)) := by
  obtain ⟨d1, rfl⟩ : ∃ d, z1 = x1 + d := ⟨z1 - x1, by abel⟩
  obtain ⟨d2, rfl⟩ : ∃ d, z2 = x2 + d := ⟨z2 - x2, by abel⟩
  simp only [add_sub_cancel_left] at hm ⊢
  have e1 : ⟪x1, d1⟫ = -‖d1‖ ^ 2 / 2 := by
    have := norm_add_sq_real x1 d1
    rw [k1, h1] at this; linarith
  have e2 : ⟪x2, d2⟫ = -‖d2‖ ^ 2 / 2 := by
    have := norm_add_sq_real x2 d2
    rw [k2, h2] at this; linarith
  have u2 : ‖x1 - x2‖ ^ 2 = 2 - 2 * s := by rw [norm_sub_sq_real, h1, h2, hs]; ring
  have zz : ⟪x1 + d1, x2 + d2⟫ = s + ⟪x2, d1⟫ + ⟪x1, d2⟫ + ⟪d1, d2⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hs, real_inner_comm x2 d1]; ring
  have r2 : ‖x1 + d1 - (x2 + d2)‖ ^ 2 = 2 - 2 * (s + ⟪x2, d1⟫ + ⟪x1, d2⟫ + ⟪d1, d2⟫) := by
    rw [norm_sub_sq_real, k1, k2, zz]; ring
  have t2 : ‖d1 - d2‖ ^ 2 = ‖d1‖ ^ 2 + ‖d2‖ ^ 2 - 2 * ⟪d1, d2⟫ := by rw [norm_sub_sq_real]; ring
  have t3 : ‖d1 + d2‖ ^ 2 = ‖d1‖ ^ 2 + ‖d2‖ ^ 2 + 2 * ⟪d1, d2⟫ := by rw [norm_add_sq_real]; ring
  have p : ⟪x1 - x2, d1 - d2⟫ = -(‖d1‖ ^ 2 + ‖d2‖ ^ 2) / 2 - ⟪x2, d1⟫ - ⟪x1, d2⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, e1, e2]; ring
  have q : ⟪x1 + d1 - (x2 + d2), d1 - d2⟫ = (‖d1‖ ^ 2 + ‖d2‖ ^ 2) / 2 - ⟪x2, d1⟫ - ⟪x1, d2⟫ - 2 * ⟪d1, d2⟫ := by
    rw [show x1 + d1 - (x2 + d2) = (x1 - x2) + (d1 - d2) by abel, inner_add_left, p, real_inner_self_eq_norm_sq, t2]
    ring
  have s0 : -1 ≤ s := by
    have := (abs_le.mp (abs_real_inner_le_norm x1 x2)).1
    rw [h1, h2, hs] at this; linarith
  have q0 : (2 - 2 * s) ≠ 0 := by intro h; linarith
  have u0 : 0 < ‖x1 - x2‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h => q0 ?_
    rw [← u2, h]; norm_num
  have A := lin_bound (d := d1) h1 h2 hs
  have B := lin_bound (d := d2) h2 h1 ((real_inner_comm x1 x2).trans hs)
  rw [e1] at A
  rw [e2] at B
  rw [p, q, ← u2, Real.sqrt_sq u0.le]
  refine pair_real u0 (norm_nonneg _) (norm_nonneg (d1 - d2)) u2 r2 t2 ?_ ?_ ?_ s0 s1 s2 ?_ ?_ ?_ ?_ hm
  · calc ‖x1 - x2‖ = ‖x1 + d1 - (x2 + d2) - (d1 - d2)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  · rw [u2, mul_comm, mul_inv_cancel_left₀ q0, e1, e2]; ring
  · rw [u2, mul_comm, mul_inv_cancel_left₀ q0]
  · rw [r2, ← zz]; linarith
  · refine le_trans (le_of_eq ?_) A; ring
  · refine le_trans (le_of_eq ?_) B; ring
  · linarith [sq_nonneg ‖d1 + d2‖]

end
end P24.Ref
