import P24.AngSide

/-! # One side of a face, second part: nodes outside the range, and the complete statement -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open T24.One (at' U0 D0 DN DE UL DL TQ sumI)
open Finset

theorem out_lo : ∀ lo < 27, T24.Ang.R26 >>> (64 * (26 - lo)) = T24.One.lan (fun n => if n < lo then 1 else 0) := by decide +kernel
theorem out_hi : ∀ hi < 26, (T24.Ang.R26 >>> (64 * (hi + 1))) <<< (64 * (hi + 1)) = T24.One.lan (fun n => if hi < n then 1 else 0) := by decide +kernel
theorem R26_lt : T24.Ang.R26 < 2^1664 := by decide +kernel

theorem outs_eq (lo hi : ℕ) : ∃ o : Fin 26 → ℕ, T24.Ang.outs lo hi = pn 26 o ∧ ∀ n, o n ≤ 2^61 ∧ (lo ≤ n → n ≤ hi → o n = 0) := by
  have a : T24.Ang.R26 >>> (64 * (26 - lo)) = pn 26 fun n => if (n : ℕ) < lo then 1 else 0 := by
    have e : 26 - lo = 26 - min lo 26 := by omega
    rw [e, out_lo _ (by omega), lan_pn]
    refine pn_congr _ fun n => ?_
    by_cases h : (n : ℕ) < lo
    · rw [if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]; rfl
  have b : (T24.Ang.R26 >>> (64 * (hi + 1))) <<< (64 * (hi + 1)) = pn 26 fun n => if hi < (n : ℕ) then 1 else 0 := by
    rcases lt_or_ge hi 26 with h|h
    · rw [out_hi _ h, lan_pn]
      refine pn_congr _ fun n => ?_
      split_ifs <;> rfl
    · have z : T24.Ang.R26 >>> (64 * (hi + 1)) = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (R26_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [z, Nat.zero_shiftLeft, pn_congr 26 (g := fun _ => 0) fun n => if_neg (by omega)]
      simp [pn, P24.Walk.pl]
  refine ⟨fun n => ((if (n : ℕ) < lo then 1 else 0) + (if hi < (n : ℕ) then 1 else 0)) * 2^60, ?_, fun n => ⟨?_, fun h1 h2 => ?_⟩⟩
  · unfold T24.Ang.outs
    simp only [oa, om, os, ol, or', Nat.succ_eq_add_one]
    rw [a, b, pn_add, Nat.shiftLeft_eq, pn_mul]
  · show ((if (n : ℕ) < lo then 1 else 0) + (if hi < (n : ℕ) then 1 else 0)) * 2^60 ≤ 2^61
    split_ifs <;> decide
  · show ((if (n : ℕ) < lo then 1 else 0) + (if hi < (n : ℕ) then 1 else 0)) * 2^60 = 0
    rw [if_neg (by omega), if_neg (by omega)]; norm_num

theorem ifz0 {α : Type} (a b : α) : T24.Ang.ifz 0 a b = a := rfl
theorem ifzs {α : Type} (k : ℕ) (a b : α) : T24.Ang.ifz (k+1) a b = b := rfl
theorem val_eq (sg : ℕ) (x z : ℕ → ℕ) : ∃ f : Fin 26 → ℕ, T24.Ang.ifz sg (T24.Ang.valP (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5))
      (T24.Ang.valM (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) = pn 26 f ∧
      ∀ n : Fin 26, (f n : ℤ) = vv sg x z n + 2^21 * sx6 x + 2^39 * sx6 z := by
  cases sg with
  | zero =>
    obtain ⟨f, a, b⟩ := valP_eq x z
    exact ⟨f, by rw [ifz0, a], fun n => by rw [b n, vv, if_pos rfl]⟩
  | succ k =>
    obtain ⟨f, a, b⟩ := valM_eq x z
    exact ⟨f, by rw [ifzs, a], fun n => by rw [b n, vv, if_neg (Nat.succ_ne_zero k), ← sub_eq_add_neg]⟩
theorem vv_le {x z : ℕ → ℕ} (hx : ∀ l, x l < 2^36) (hz : ∀ l, z l < 2^17) (sg : ℕ) {n : ℕ} (hn : n < 26) : 2^57 + 2^50 ≤ vv sg x z n ∧ vv sg x z n < 2^61 := by
  obtain ⟨a, b, -⟩ := bnd n hn
  have c := ls_le hx UL n
  have d := abs_le.mp (lz_le hz n)
  unfold vv; split_ifs
  · exact ⟨by linarith [c.2, d.1], by linarith [c.1, d.2]⟩
  · exact ⟨by linarith [c.2, d.2], by linarith [c.1, d.1]⟩
/-- the correction at a node -/
def mc (x : ℕ → ℕ) (lb m : ℕ) (n : Fin 26) : ℕ := max (cc x lb m n) (up (fun k : Fin 26 => cc x lb m k) n)
theorem mc_lt {x : ℕ → ℕ} (hx : ∀ l, x l < 2^36) {lb m : ℕ} (hl : lb < 2^18) (hm : m < 2^18) (n : Fin 26) : mc x lb m n < 2^50 := by
  refine max_lt (cc_lt hx hl hm n.2) ?_
  unfold up; split_ifs
  · decide
  · exact cc_lt hx hl hm (by omega)

/-- **A side.**  All 26 lanes stay below `2^62`; at the nodes of the range they are the value minus the larger one of the two neighbouring corrections. -/
theorem side2_eq {x z : ℕ → ℕ} (hx : ∀ l, x l < 2^36) (hz : ∀ l, z l < 2^17) {sg lb m : ℕ} (hl : lb < 2^18) (hm : m < 2^18) (lo hi : ℕ) :
    ∃ Y : Fin 26 → ℕ, T24.Ang.side2 sg (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) lb m lo hi = pn 26 Y ∧
      ∀ n : Fin 26, Y n < 2^62 ∧ (lo ≤ n → n ≤ hi → (Y n : ℤ) = vv sg x z n - mc x lb m n) := by
  obtain ⟨f, ef, hf⟩ := val_eq sg x z
  obtain ⟨o, eo, ho⟩ := outs_eq lo hi
  have C := mc_lt hx hl hm
  have B (n : Fin 26) := vv_le hx hz sg n.2
  have g (n : Fin 26) : mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1 ≤ f n := by
    have := hf n; have := B n; have := C n
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  refine ⟨fun n => f n - (mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1) + o n, ?_, fun n => ?_⟩
  · unfold T24.Ang.side2 T24.Ang.side3
    simp only [oa, om, os, ol]
    rw [ef, eo, show x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = sx6 x from rfl, show z 0 + z 1 + z 2 + z 3 + z 4 + z 5 = sx6 z from rfl,
      curv_eq hx hl hm, show (pn 26 fun n => max (cc x lb m n) (up (fun k : Fin 26 => cc x lb m k) n)) = pn 26 (mc x lb m) from rfl, R26_eq, mul_pn, pn_add, pn_sub _ g, pn_add]
  · have h1 := hf n; have h2 := B n; have h3 := C n; have h4 := g n; have h5 := ho n
    have key : ((f n - (mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1) : ℕ) : ℤ) = vv sg x z n - (mc x lb m n : ℕ) := by
      rw [Nat.cast_sub h4, h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; push_cast; ring
    have lt : f n - (mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1) < 2^61 := by
      have : ((f n - (mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1) : ℕ) : ℤ) < 2^61 := by rw [key]; linarith [Int.natCast_nonneg (mc x lb m n)]
      exact_mod_cast this
    refine ⟨?_, fun a b => ?_⟩
    · calc _ < 2^61 + 2^61 := Nat.add_lt_add_of_lt_of_le lt h5.1
        _ = 2^62 := by norm_num
    · show ((f n - (mc x lb m n + ((sx6 x <<< 21) + (sx6 z <<< 39)) * 1) + o n : ℕ) : ℤ) = _
      rw [h5.2 a b, add_zero, key]
end P24.Ang
