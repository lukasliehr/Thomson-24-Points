import P24.Lib
import T24.Curv

/-! # The residues of the corner test stand for integers of bounded size -/
namespace P24.Curv
open T24.Curv (MM N1 ge0 ifz both f13 K4 Cst Iv)

theorem MM_eq : MM = 2 * 2^511 := by decide +kernel
theorem N1_eq : N1 + 1 = MM := by decide +kernel

/-- `n` is the integer `v` modulo `2^512`, and `v` has at most `k` bits -/
structure Re (n : ℕ) (v : ℤ) (k : ℕ) : Prop where
  cast : ∃ q : ℤ, (n : ℤ) = v + q * (MM : ℤ)
  bd : |v| ≤ 2^k

theorem Re.add {a b : ℕ} {u v : ℤ} {j k : ℕ} (h : Re a u j) (g : Re b v k) : Re (Nat.add a b) (u + v) (max j k + 1) := by
  obtain ⟨q, hq⟩ := h.cast; obtain ⟨r, hr⟩ := g.cast
  refine ⟨⟨q + r, by rw [show Nat.add a b = a + b from rfl, Nat.cast_add, hq, hr]; ring⟩, ?_⟩
  have h1 : (2:ℤ)^j ≤ 2^(max j k) := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2:ℤ)^k ≤ 2^(max j k) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  calc |u + v| ≤ |u| + |v| := abs_add_le _ _
    _ ≤ 2^(max j k) + 2^(max j k) := add_le_add (h.bd.trans h1) (g.bd.trans h2)
    _ = 2^(max j k + 1) := by rw [pow_succ]; ring
theorem Re.mul {a b : ℕ} {u v : ℤ} {j k : ℕ} (h : Re a u j) (g : Re b v k) : Re (Nat.mul a b) (u * v) (j + k) := by
  obtain ⟨q, hq⟩ := h.cast; obtain ⟨r, hr⟩ := g.cast
  refine ⟨⟨u * r + v * q + q * r * (MM : ℤ), by rw [show Nat.mul a b = a * b from rfl, Nat.cast_mul, hq, hr]; ring⟩, ?_⟩
  rw [abs_mul, pow_add]; exact mul_le_mul h.bd g.bd (abs_nonneg _) (by positivity)
theorem Re.mod {a : ℕ} {u : ℤ} {k : ℕ} (h : Re a u k) : Re (Nat.mod a MM) u k := by
  obtain ⟨q, hq⟩ := h.cast
  refine ⟨⟨q - (a / MM : ℕ), ?_⟩, h.bd⟩
  have e : ((a % MM : ℕ) : ℤ) = a - (MM : ℤ) * (a / MM : ℕ) := by
    have := Nat.mod_add_div a MM
    zify at this ⊢; linarith
  rw [show Nat.mod a MM = a % MM from rfl, e, hq]; ring
/-- a number that is what it is -/
theorem Re.nat {a k : ℕ} (h : a ≤ 2^k) : Re a (a : ℤ) k :=
  ⟨⟨0, by ring⟩, by rw [abs_of_nonneg (Int.natCast_nonneg a)]; exact_mod_cast h⟩
/-- a constant that stands for a negative number -/
theorem Re.neg {a k m : ℕ} (h : a + m = MM) (hm : m ≤ 2^k) : Re a (-(m : ℤ)) k := by
  refine ⟨⟨1, by rw [← h]; push_cast; ring⟩, by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)]; exact_mod_cast hm⟩
theorem Re.congr {a k j : ℕ} {u v : ℤ} (h : Re a u k) (e : u = v) (l : k ≤ j) : Re a v j :=
  ⟨e ▸ h.cast, (e ▸ h.bd).trans (pow_le_pow_right₀ (by norm_num) l)⟩

theorem sign {n k : ℕ} {v : ℤ} (h : Re n v k) (hk : k ≤ 510) : Nat.shiftRight (Nat.mod n MM) 511 = 0 ↔ 0 ≤ v := by
  have b : |v| < 2^511 := h.bd.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  obtain ⟨q, hq⟩ := h.mod.cast
  have l : Nat.mod n MM < MM := Nat.mod_lt _ (by rw [MM_eq]; positivity)
  rw [show Nat.shiftRight (Nat.mod n MM) 511 = Nat.mod n MM / 2^511 from Nat.shiftRight_eq_div_pow _ _]
  generalize Nat.mod n MM = m at hq l
  rw [MM_eq] at hq l
  have p : 0 < 2^511 := by positivity
  push_cast at hq
  have b' := abs_lt.mp b
  rw [Nat.div_eq_zero_iff]
  have p' : (0:ℤ) < 2^511 := by positivity
  zify at l ⊢
  generalize (2:ℤ)^511 = P at *
  have q1 : q < 2 := by by_contra c; nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp c) p'.le]
  have q2 : -1 < q + 0 := by by_contra c; nlinarith [mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) p'.le, Int.natCast_nonneg m]
  have q3 : q = 0 ∨ q = 1 := by omega
  rcases q3 with rfl|rfl
  · constructor
    · intro _; have := Int.natCast_nonneg m; linarith
    · intro _; right; linarith
  · constructor
    · rintro (h|h) <;> linarith
    · intro _; exfalso; linarith
theorem ge0_sound {n k : ℕ} {v : ℤ} (h : Re n v k) (hk : k ≤ 510) (g : ge0 n = true) : 0 ≤ v :=
  (sign h hk).mp (Nat.eq_of_beq_eq_true g)
/-- `lh` is the least product with a number between `l` and `h` -/
theorem re_lh {z l h : ℕ} {v a b : ℤ} {i j k : ℕ} (hz : Re z v i) (hl : Re l a j) (hh : Re h b k) (hi : i ≤ 510) :
    Re (T24.Curv.lh z l h) (if 0 ≤ v then v * a else v * b) (i + max j k) := by
  have s := sign hz hi
  have m1 := hz.mul hl; have m2 := hz.mul hh
  unfold T24.Curv.lh
  by_cases hv : 0 ≤ v
  · rw [if_pos hv, show (Nat.shiftRight (Nat.mod z MM) 511) = 0 from s.mpr hv]; exact m1.congr rfl (by omega)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => hv (s.mp h))
    rw [if_neg hv, hm]; exact m2.congr rfl (by omega)

theorem both_iff {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
theorem f13_le (h i : ℕ) : f13 h i ≤ 2^13 := (Nat.and_le_right (n := Nat.shiftRight h i) (m := 8191)).trans (by norm_num)
end P24.Curv
