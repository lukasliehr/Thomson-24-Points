import P24.TermGood

/-! # The force at one point in the direction of another point

At a stationary configuration the tangential force at `X i`, projected on `X g`, is zero.  The term of `g` itself is
`(1 + v) / (2 s)` with `v = ⟪X i, X g⟫` and `s = ‖X i - X g‖`; the other forces are replaced by approximations `P` with the errors `E`. -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

theorem cond_force {X : Config} (hx : ∀ i, ‖X i‖ = 1) (hinj : Function.Injective X) (hs : stationary X) (i g : Label) (hg : g ≠ i) {c H : ℝ} (hc : 0 ≤ c) (hH : |H| ≤ 1)
    {P E : Label → ℝ} {y : ℝ} (hE : ∀ j, j ≠ i → j ≠ g → |P j - c * ‖X i - X j‖⁻¹ ^ 3| ≤ E j)
    (hy : c * H * (1 + ⟪X i, X g⟫) / (2 * ‖X i - X g‖) ≤ y) :
    0 ≤ y + ∑ j, if j ≠ i ∧ j ≠ g then E j + H * P j * (⟪X j, X g⟫ - ⟪X i, X j⟫ * ⟪X i, X g⟫) else 0 := by
  have one : ∀ j, ⟪X j, X j⟫ = (1 : ℝ) := fun j => by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  let q : Label → ℝ := fun j => ⟪X j, X g⟫ - ⟪X i, X j⟫ * ⟪X i, X g⟫
  let r : Label → ℝ := fun j => ‖X i - X j‖⁻¹ ^ 3
  have qi : q i = 0 := by simp only [q, one, one_mul, sub_self]
  -- the bracket is the inner product of two tangential parts
  have q1 : ∀ j, |q j| ≤ 1 := by
    intro j
    have n : ∀ k, ‖X k - ⟪X i, X k⟫ • X i‖ ≤ 1 := by
      intro k
      have h : ‖X k - ⟪X i, X k⟫ • X i‖ ^ 2 ≤ 1 := by
        rw [norm_sub_sq_real, norm_smul, hx, hx, real_inner_smul_right, real_inner_comm (X i) (X k), Real.norm_eq_abs, mul_one, sq_abs]
        nlinarith [mul_self_nonneg ⟪X i, X k⟫]
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp h
    have e : q j = ⟪X j - ⟪X i, X j⟫ • X i, X g - ⟪X i, X g⟫ • X i⟫ := by
      simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, one]
      rw [real_inner_comm (X i) (X j)]; ring
    rw [e]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_one₀ (n j) (norm_nonneg _) (n g))
  -- the projected force
  have bal : ∑ j, r j * q j = 0 := by
    have h := congrArg (fun z => ⟪z, X g⟫) (hs i)
    simp only [sum_inner, inner_zero_left, real_inner_smul_left, inner_sub_left] at h
    exact h
  -- the term of `g`
  have s0 : 0 < ‖X i - X g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hg (hinj e).symm)
  have tg : r g * q g = (1 + ⟪X i, X g⟫) / (2 * ‖X i - X g‖) := by
    have s2 : ‖X i - X g‖ ^ 2 = 2 - 2 * ⟪X i, X g⟫ := by rw [norm_sub_sq_real, hx, hx]; ring
    have v : ⟪X i, X g⟫ = 1 - ‖X i - X g‖ ^ 2 / 2 := by linarith
    simp only [r, q, one]
    rw [v]
    generalize ‖X i - X g‖ = s at *
    field_simp
    ring
  -- one term
  have term : ∀ j, c * H * (r j * q j) ≤ (if j = g then c * H * (r g * q g) else 0) + (if j ≠ i ∧ j ≠ g then E j + H * P j * q j else 0) := by
    intro j
    by_cases a : j = g
    · rw [if_pos a, if_neg (fun h => h.2 a), a, add_zero]
    · by_cases b : j = i
      · rw [if_neg a, if_neg (fun h => h.1 b), b, qi]; simp
      · rw [if_neg a, if_pos ⟨b, a⟩, zero_add]
        have d : |H * q j * (c * r j - P j)| ≤ E j := by
          have h1 : |H * q j| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hH (abs_nonneg _) (q1 j)
          have h2 : |c * r j - P j| ≤ E j := by rw [abs_sub_comm]; exact hE j b a
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2
        have := (abs_le.mp d).2
        linarith [show c * H * (r j * q j) = H * q j * (c * r j - P j) + H * P j * q j by ring]
  have all := sum_le_sum fun j (_ : j ∈ (univ : Finset Label)) => term j
  rw [← mul_sum, bal, mul_zero, sum_add_distrib, sum_ite_eq' univ g, if_pos (mem_univ g), tg] at all
  have e : c * H * ((1 + ⟪X i, X g⟫) / (2 * ‖X i - X g‖)) = c * H * (1 + ⟪X i, X g⟫) / (2 * ‖X i - X g‖) := (mul_div_assoc _ _ _).symm
  rw [e] at all
  exact all.trans (add_le_add_left hy _)

end P24.Term
end
