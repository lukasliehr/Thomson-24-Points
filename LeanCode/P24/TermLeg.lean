import P24.Harmonic
import Mathlib.Analysis.Calculus.MeanValue

/-! # The Legendre polynomials in powers of `1 - t` -/

noncomputable section
namespace P24.Term
open Finset

def lc (l k j : ℕ) : ℝ := Zonal.top l (k + j) * (-1) ^ j / (j.factorial : ℝ)

theorem lc_succ (l k j : ℕ) : -(((j + 1 : ℕ) : ℝ) * lc l k (j + 1)) = lc l (k + 1) j := by
  unfold lc
  rw [show k + 1 + j = k + (j + 1) by ring, Nat.factorial_succ]
  have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, pow_succ]
  field_simp

theorem D_expand (l : ℕ) : ∀ i k : ℕ, k + i = l → ∀ x : ℝ, Zonal.D l k x = ∑ j ∈ range (i + 1), lc l k j * (1 - x) ^ j
  | 0, k, h, x => by
    obtain rfl : k = l := h
    rw [Zonal.D_eq_top]; simp [lc]
  | i + 1, k, h, x => by
    have ih := D_expand l i (k + 1) (by omega)
    have hd : ∀ y : ℝ, HasDerivAt (fun x => Zonal.D l k x - ∑ j ∈ range (i + 1 + 1), lc l k j * (1 - x) ^ j) 0 y := by
      intro y
      have h1 := Zonal.D_deriv (show k ≤ l by omega) y
      have h2 : HasDerivAt (fun x : ℝ => ∑ j ∈ range (i + 1 + 1), lc l k j * (1 - x) ^ j)
          (∑ j ∈ range (i + 1), lc l (k + 1) j * (1 - y) ^ j) y := by
        have h3 : (fun x : ℝ => ∑ j ∈ range (i + 1 + 1), lc l k j * (1 - x) ^ j) =
            fun x => (∑ j ∈ range (i + 1), lc l k (j + 1) * (1 - x) ^ (j + 1)) + lc l k 0 := by
          funext x; rw [sum_range_succ']; simp
        rw [h3]
        refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun j _ => ?_)
        have h4 := (((hasDerivAt_id y).const_sub 1).pow (j + 1)).const_mul (lc l k (j + 1))
        refine h4.congr_deriv ?_
        rw [← lc_succ]
        simp only [id, Nat.add_sub_cancel]
        ring
      have h5 := h1.sub h2
      rw [ih y, sub_self] at h5
      exact h5
    have hc := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 1
    have h1 : Zonal.D l k 1 - ∑ j ∈ range (i + 1 + 1), lc l k j * (1 - (1 : ℝ)) ^ j = 0 := by
      rw [Zonal.D_one (by omega), sum_range_succ']
      simp [lc]
    rw [h1] at hc
    linarith

/-- the coefficient of `(1 - t) ^ j`, without the sign and the factor `2 ^ j` -/
def lb (l j : ℕ) : ℕ := l.choose j * (l + j).choose j

theorem top_eq (l : ℕ) : ∀ j ≤ l, Zonal.top l j = (lb l j : ℝ) * (j.factorial : ℝ) / 2 ^ j
  | 0, _ => by simp [Zonal.top, lb]
  | j + 1, h => by
    have ih := top_eq l j (by omega)
    have e : Zonal.top l (j + 1) = Zonal.top l j * (Zonal.μ l j / (2 * ((j : ℝ) + 1))) := by
      unfold Zonal.top; rw [prod_range_succ]
    rw [e, ih]
    have h1 : (l.choose (j + 1) : ℝ) * (j + 1) = l.choose j * (l - j) := by
      have := Nat.choose_succ_right_eq l j
      have h2 : ((l - j : ℕ) : ℝ) = l - j := Nat.cast_sub (by omega)
      rw [← h2]; exact_mod_cast this
    have h3 : ((l + (j + 1)).choose (j + 1) : ℝ) * (j + 1) = (l + j).choose j * (l + j + 1) := by
      have := Nat.add_one_mul_choose_eq (l + j) j
      have h4 : ((l + j + 1).choose (j + 1) : ℝ) * (j + 1) = (l + j + 1) * (l + j).choose j := by exact_mod_cast this.symm
      rw [show l + (j + 1) = l + j + 1 by ring, h4]; ring
    have h5 : (lb l (j + 1) : ℝ) * ((j : ℝ) + 1) ^ 2 = lb l j * ((l - j) * (l + j + 1)) := by
      unfold lb
      push_cast
      linear_combination ((l + (j + 1)).choose (j + 1) : ℝ) * (j + 1) * h1 + (l.choose j : ℝ) * (l - j) * h3
    have h6 : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ, Zonal.μ]
    push_cast
    field_simp
    linear_combination -h5

theorem P_expand (l : ℕ) (t : ℝ) :
    Zonal.P l t = ∑ j ∈ range (l + 1), (-1) ^ j * (lb l j : ℝ) / 2 ^ j * (1 - t) ^ j := by
  unfold Zonal.P
  rw [D_expand l l 0 (by ring) t]
  refine sum_congr rfl fun j hj => ?_
  rw [lc, zero_add, top_eq l j (by have := mem_range.mp hj; omega)]
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- a table of the numbers `lb` for `l ≤ 18` -/
theorem lb_zero {l j : ℕ} (h : l < j) : lb l j = 0 := by unfold lb; rw [Nat.choose_eq_zero_of_lt h, zero_mul]

end P24.Term
