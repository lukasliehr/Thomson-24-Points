import P24.PriceCalcHor
import P24.PriceCheck
/-!
# The numbers `C` with 15 coefficients
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
set_option exponentiation.threshold 3000
/-- bits which are zero if all coefficients are at most `2^95` -/
def MK : ℕ := (∑ m ∈ range 15, 255 * 2^(104 * m + 96)) + (2^2048 - 2^1560)
theorem MK_bits : ∀ i < 2048, (1560 ≤ i ∨ 96 ≤ i % 104) → MK.testBit i = true := by decide +kernel
/-- coefficient number `m` -/
def cd (C m : ℕ) : ℤ := ((C / 2^(104 * m) % 2^104 : ℕ) : ℤ) - 2^95
theorem dig_sum (w C n : ℕ) : C % 2^(w * n) = ∑ m ∈ range n, (C / 2^(w * m) % 2^w) * 2^(w * m) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ← ih, mul_add, mul_one, pow_add, Nat.mod_mul]; ring
theorem cw_of {C : ℕ} (h0 : C < 2^2048) (h : C &&& MK = 0) : Cw C (cd C) := by
  have b : ∀ i, (1560 ≤ i ∨ 96 ≤ i % 104) → C.testBit i = false := by
    intro i hi
    rcases lt_or_ge i 2048 with g | g
    · have := congrArg (fun n => n.testBit i) h
      simpa [Nat.testBit_and, MK_bits i g hi] using this
    · exact Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by norm_num) g))
  have l : C < 2^1560 := Nat.lt_pow_two_of_testBit _ fun i hi => b i (Or.inl hi)
  have d : ∀ m, C / 2^(104 * m) % 2^104 < 2^96 := by
    intro m
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rcases lt_or_ge i 104 with g | g
    · rw [b (i + 104 * m) (Or.inr (by omega))]; simp
    · simp [not_lt.mpr g]
  refine ⟨?_, fun m => ?_⟩
  · have := dig_sum 104 C 15
    rw [Nat.mod_eq_of_lt l] at this
    have t := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_sum] at t
    rw [t]
    refine sum_congr rfl fun m _ => ?_
    rw [cd]; push_cast; ring
  · rw [cd, abs_le]; have := d m; constructor <;> omega
theorem CF_cw : Cw CF (cd CF) := cw_of (by decide +kernel) (by decide +kernel)
end P24.PriceCalc
