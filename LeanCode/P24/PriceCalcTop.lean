import P24.PriceCalcLane
/-!
# Lanes: a test of the highest bits after a subtraction
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.Walk
/-- the number with `f β` in the lane `β < n` of width `w` -/
def ln (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ e ∈ range n, f e * 2^(w * e)
theorem ln_add (w n : ℕ) (f g : ℕ → ℕ) : ln w n f + ln w n g = ln w n fun e => f e + g e := by simp only [ln, ← sum_add_distrib, add_mul]
theorem ln_mul (w n : ℕ) (f : ℕ → ℕ) (c : ℕ) : ln w n f * c = ln w n fun e => f e * c := by
  simp only [ln, sum_mul]; exact sum_congr rfl fun _ _ => by ring
theorem mul_ln (w n : ℕ) (f : ℕ → ℕ) (c : ℕ) : c * ln w n f = ln w n fun e => c * f e := by
  rw [mul_comm, ln_mul]; simp only [mul_comm]
theorem ln_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ e < n, f e = g e) : ln w n f = ln w n g := sum_congr rfl fun e he => by rw [h e (mem_range.mp he)]
theorem ln_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ e < n, g e ≤ f e) : ln w n f - ln w n g = ln w n fun e => f e - g e := by
  have : ln w n (fun e => f e - g e) + ln w n g = ln w n f := by
    rw [ln_add]; exact ln_congr fun e he => Nat.sub_add_cancel (h e he)
  omega
theorem ln_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ e < n, f e < 2^w) : ln w n f < 2^(w * n) := by
  induction n with
  | zero => simp [ln]
  | succ n ih =>
    have a := ih fun e he => h e (by omega)
    rw [ln, sum_range_succ, ← ln]
    have b := h n (by omega)
    calc ln w n f + f n * 2^(w*n) < 2^(w*n) + f n * 2^(w*n) := Nat.add_lt_add_right a _
      _ = (f n + 1) * 2^(w*n) := by ring
      _ ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ b
      _ = _ := by rw [← pow_add]; congr 1; ring
theorem ln_bit {w n : ℕ} (hw : 0 < w) {f : ℕ → ℕ} (h : ∀ e < n, f e < 2^w) {e r : ℕ} (he : e < n) (hr : r < w) : (ln w n f).testBit (w * e + r) = (f e).testBit r := by
  have := testBit_pl_at (w := w) (e := (Fin.val : Fin n → ℕ)) Fin.val_injective (f := fun a => f a) (fun a => h a a.2) ⟨e, he⟩ hr
  rw [ln, lane_sum]; exact this
/-- the content of a lane is determined -/
theorem ln_inj {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ} (hf : ∀ e < n, f e < 2^w) (hg : ∀ e < n, g e < 2^w) (h : ln w n f = ln w n g) : ∀ e < n, f e = g e := by
  intro e he
  refine Nat.eq_of_testBit_eq fun r => ?_
  rcases lt_or_ge r w with hr | hr
  · rw [← ln_bit hw hf he hr, h, ln_bit hw hg he hr]
  · have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hr
    rw [Nat.testBit_lt_two_pow ((hf e he).trans_le p), Nat.testBit_lt_two_pow ((hg e he).trans_le p)]
/-- If the bits `w - 1` of all lanes of `X - Y` are set, then `x - y ≥ 2^(w-1)` in every lane.  `Y` has a common part `c` without a known bound. -/
theorem top_test {n v : ℕ} (hn : 0 < n) {x y : ℕ → ℕ} {c : ℕ} (hx : ∀ e < n, 2^(v+2) ≤ x e ∧ x e < 2^(v+2) + 2^v) (hy : ∀ e < n, y e < 2^v)
    (h : (ln (v+3) n x - ln (v+3) n fun e => c + y e) &&& ln (v+3) n (fun _ => 2^(v+2)) = ln (v+3) n fun _ => 2^(v+2)) : ∀ e < n, c + y e + 2^(v+2) ≤ x e := by
  have p1 : 2^(v+3) = 2 * 2^(v+2) := by rw [pow_succ]; ring
  have p2 : 2^(v+2) = 4 * 2^v := by rw [pow_add]; ring
  have p0 : 0 < 2^v := by positivity
  have xl : ∀ e < n, x e < 2^(v+3) := fun e he => by have := hx e he; omega
  have bits : ∀ e < n, (ln (v+3) n x - ln (v+3) n fun e => c + y e).testBit ((v+3) * e + (v+2)) = true := by
    intro e he
    have := congrArg (fun N => N.testBit ((v+3) * e + (v+2))) h
    simp only [Nat.testBit_and] at this
    rw [ln_bit (by omega) (fun _ _ => by omega) he (by omega), Nat.testBit_two_pow_self, Bool.and_true] at this
    exact this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the last lane bounds `c`
  have t1 := Nat.ge_two_pow_of_testBit (bits m (by omega))
  have X1 : ln (v+3) (m+1) x < (x m + 1) * 2^((v+3) * m) := by
    have a := ln_lt (w := v+3) (n := m) (f := x) fun e he => xl e (by omega)
    rw [ln, sum_range_succ, ← ln]; linarith
  have Y1 : (c + y m) * 2^((v+3) * m) ≤ ln (v+3) (m+1) fun e => c + y e := by rw [ln, sum_range_succ]; exact Nat.le_add_left _ _
  have c1 : c + y m + 2^(v+2) ≤ x m := by
    rw [pow_add 2 ((v+3)*m)] at t1
    have q : 0 < 2^((v+3) * m) := by positivity
    have : (c + y m + 2^(v+2)) * 2^((v+3) * m) < (x m + 1) * 2^((v+3) * m) := by
      have : 0 < 2^((v+3) * m) * 2^(v+2) := by positivity
      nlinarith [Nat.sub_add_cancel (show ln (v+3) (m+1) (fun e => c + y e) ≤ ln (v+3) (m+1) x by omega)]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  have cl : c < 2^v := by have := hx m (by omega); omega
  have le : ∀ e < m + 1, c + y e ≤ x e := fun e he => by have := hx e he; have := hy e he; omega
  rw [ln_sub le] at bits
  intro e he
  have b := bits e he
  rw [ln_bit (by omega) (fun e he => by have := xl e he; omega) he (by omega)] at b
  have := Nat.ge_two_pow_of_testBit b
  omega
end P24.PriceCalc
