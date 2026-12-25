import P24.TermGood

/-! # The force identity with approximate forces

At a stationary configuration the tangential forces at every point add up to zero.  `P` approximates the forces
`c / ‖X i - X j‖ ^ 3` with the errors `E`, `L` are arbitrary weights. -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

theorem force_bound {X : Config} (hx : ∀ i, ‖X i‖ = 1) (hs : stationary X) (i : Label) {P L E : Label → ℝ} {c B : ℝ}
    (hE : ∀ j, j ≠ i → |P j - c * (‖X i - X j‖⁻¹) ^ 3| ≤ E j) (hB : ∑ j, |L j| ≤ B) :
    -(2 * B * ∑ j, if j ≠ i then E j else 0) ≤
      ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * (L h * P j + L j * P h) := by
  let y : Label → V := fun j => X j - ⟪X i, X j⟫ • X i
  have hii : ⟪X i, X i⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have yy : ∀ j h, ⟪y j, y h⟫ = ⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫ := by
    intro j h
    simp only [y, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hii]
    rw [real_inner_comm (X i) (X j)]; ring
  have yi : y i = 0 := by simp only [y, hii, one_smul, sub_self]
  have yn : ∀ j, ‖y j‖ ≤ 1 := by
    intro j
    have h : ‖y j‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, yy, real_inner_self_eq_norm_sq, hx]
      nlinarith [mul_self_nonneg ⟪X i, X j⟫]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h
  have e1 : ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * (L h * P j + L j * P h) =
      2 * ⟪∑ j, P j • y j, ∑ h, L h • y h⟫ := by
    have a : ⟪∑ j, P j • y j, ∑ h, L h • y h⟫ = ∑ j, ∑ h, ⟪y j, y h⟫ * (L h * P j) := by
      rw [sum_inner]
      refine sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      exact sum_congr rfl fun h _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
    have b : ∑ j, ∑ h, ⟪y j, y h⟫ * (L h * P j) = ∑ j, ∑ h, ⟪y j, y h⟫ * (L j * P h) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun h _ => by rw [real_inner_comm]
    calc _ = ∑ j, ∑ h, ⟪y j, y h⟫ * (L h * P j) + ∑ j, ∑ h, ⟪y j, y h⟫ * (L j * P h) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun h _ => by rw [yy]; ring
      _ = _ := by rw [← b, ← a, two_mul]
  have e2 : ∑ j, P j • y j = ∑ j, (if j ≠ i then P j - c * (‖X i - X j‖⁻¹) ^ 3 else 0) • y j := by
    have h0 := hs i
    have h1 : ∑ j, (c * (‖X i - X j‖⁻¹) ^ 3) • y j = 0 := by
      simp only [mul_smul, ← smul_sum]
      simp only [y]
      rw [h0, smul_zero]
    rw [← sub_zero (∑ j, P j • y j), ← h1, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · rw [h, yi]; simp
    · rw [if_pos h, sub_smul]
  have n1 : ‖∑ j, P j • y j‖ ≤ ∑ j, if j ≠ i then E j else 0 := by
    rw [e2]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    by_cases h : j = i
    · simp [h]
    · rw [if_pos h, if_pos h]
      exact (mul_le_of_le_one_right (abs_nonneg _) (yn j)).trans (hE j h)
  have n2 : ‖∑ h, L h • y h‖ ≤ B := by
    refine ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)).trans hB
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (yn j)
  have n3 := abs_le.mp (abs_real_inner_le_norm (∑ j, P j • y j) (∑ h, L h • y h))
  have n4 := mul_le_mul n1 n2 (norm_nonneg _) ((norm_nonneg _).trans n1)
  rw [e1]
  linarith [n3.1]

end P24.Term
end
