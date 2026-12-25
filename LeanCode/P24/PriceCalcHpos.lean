import P24.Interface
import P24.PlanPoly
/-!
# `H >= 0` on `[.4112, .811]`, C14(a)
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceH
open Finset P24.Plan
/-- the coefficients of `21^6 10^12 H` -/
def Hc : Poly := [-1061292523146943863305, 11792535868414614354900, -50673970430809669260000, 110903190834975964000000, -132300385405713600000000, 82264067533440000000000, -20942216384000000000000]
def cutsH : List (ℤ × ℤ) := [(41000, 61050), (61050, 66062), (66062, 68568), (68568, 69821), (69821, 70448), (70448, 71075), (71075, 73581), (73581, 74207), (74207, 74834), (74834, 76087), (76087, 81100)]
theorem cutsH_ok : cutsH.all (fun p => (hom [p.1, p.2] [100000, 100000] Hc).1.all fun c => decide (0 ≤ c)) = true := by decide +kernel
theorem ev_nonneg {p : Poly} (h : p.all (fun c => decide (0 ≤ c)) = true) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ev p y := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih h.2
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    rw [ev_cons]; positivity
theorem Hc_ev (u : ℝ) : ev Hc u = 85766121000000000000 * polyH u := by
  simp only [Hc, ev_cons, ev_nil, polyH, cheb6]; push_cast; ring
theorem hom_nonneg {a b q : ℤ} {p : Poly} (q0 : 0 < q) (h : (hom [a, b] [q, q] p).1.all (fun c => decide (0 ≤ c)) = true) {u : ℝ} (h1 : a ≤ q * u) (h2 : q * u < b) : 0 ≤ ev p u := by
  have r : (0:ℝ) < b - q * u := by linarith
  have y0 : 0 ≤ (q * u - a) / (b - q * u) := div_nonneg (by linarith) r.le
  have e : (q * u - a) / (b - q * u) * (b - q * u) = q * u - a := div_mul_cancel₀ _ r.ne'
  generalize (q * u - a) / (b - q * u) = y at y0 e
  have k := hom_fst [a, b] [q, q] p y (y := u) (by simp only [ev_cons, ev_nil]; linear_combination e)
  have n := ev_nonneg h y0
  have q0' : (0:ℝ) < q := by exact_mod_cast q0
  have B : (0:ℝ) < ev [q, q] y := by simp only [ev_cons, ev_nil]; positivity
  rw [k] at n
  exact nonneg_of_mul_nonneg_right n (pow_pos B _)
theorem H_piece {a b : ℤ} (h : (hom [a, b] [100000, 100000] Hc).1.all (fun c => decide (0 ≤ c)) = true) {u : ℝ} (h1 : a ≤ 100000 * u) (h2 : 100000 * u < b) : 0 ≤ polyH u := by
  have := hom_nonneg (by norm_num) h (u := u) (by push_cast; exact h1) (by push_cast; exact h2)
  rw [Hc_ev] at this
  exact nonneg_of_mul_nonneg_right this (by norm_num)
/-- C14(a) -/
theorem polyH_nonneg {u : ℝ} (h1 : 0.4112 ≤ u) (h2 : u < 0.811) : 0 ≤ polyH u := by
  have h := cutsH_ok
  simp only [cutsH, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h
  have a0 : ((41000 : ℤ) : ℝ) ≤ 100000 * u := by push_cast; linarith
  rcases lt_or_ge (100000 * u) ((61050 : ℤ) : ℝ) with g1 | g1
  · exact H_piece c1 a0 g1
  rcases lt_or_ge (100000 * u) ((66062 : ℤ) : ℝ) with g2 | g2
  · exact H_piece c2 g1 g2
  rcases lt_or_ge (100000 * u) ((68568 : ℤ) : ℝ) with g3 | g3
  · exact H_piece c3 g2 g3
  rcases lt_or_ge (100000 * u) ((69821 : ℤ) : ℝ) with g4 | g4
  · exact H_piece c4 g3 g4
  rcases lt_or_ge (100000 * u) ((70448 : ℤ) : ℝ) with g5 | g5
  · exact H_piece c5 g4 g5
  rcases lt_or_ge (100000 * u) ((71075 : ℤ) : ℝ) with g6 | g6
  · exact H_piece c6 g5 g6
  rcases lt_or_ge (100000 * u) ((73581 : ℤ) : ℝ) with g7 | g7
  · exact H_piece c7 g6 g7
  rcases lt_or_ge (100000 * u) ((74207 : ℤ) : ℝ) with g8 | g8
  · exact H_piece c8 g7 g8
  rcases lt_or_ge (100000 * u) ((74834 : ℤ) : ℝ) with g9 | g9
  · exact H_piece c9 g8 g9
  rcases lt_or_ge (100000 * u) ((76087 : ℤ) : ℝ) with g10 | g10
  · exact H_piece c10 g9 g10
  · exact H_piece c11 g10 (by push_cast; linarith)
end P24.PriceH
