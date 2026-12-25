import P24.AngPairStm
import P24.AngGramLane

/-! # Sums of the fields of a number by one remainder -/
namespace P24.Ang
open P24 CaseGeometry Finset P24.Walk

theorem fold_add {w n W : ℕ} (h : 0 < n) (f : Fin n → ℕ) (hf : ∀ i, f i < 2^w) (hW : n * 2^w < 2^W) :
    pl W (Fin.val : Fin n → ℕ) f % (2^W - 1) = ∑ i, f i := by
  refine pl_mod W _ f ?_
  have p := Nat.two_pow_pos w
  calc (∑ i, f i) ≤ ∑ _i : Fin n, (2^w - 1) := sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hf i)
    _ = n * (2^w - 1) := by simp
    _ < 2^W - 1 := by
      have : n * (2^w - 1) + n = n * 2^w := by rw [← Nat.mul_succ]; congr 1; omega
      omega

theorem split_two (g : ℕ → ℕ) : ∀ h, (∑ v ∈ range (2 * h), g v) = (∑ i : Fin h, g (2 * i)) + ∑ i : Fin h, g (2 * i + 1) := by
  intro h
  rw [Fin.sum_univ_eq_sum_range (fun i => g (2 * i)), Fin.sum_univ_eq_sum_range (fun i => g (2 * i + 1))]
  induction h with
  | zero => simp
  | succ h ih => rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem total_two (x w h : ℕ) (hw : 0 < w) (hh : 0 < h) (big : h * 2^w < 2^(2 * w)) :
    T24.Ang.total x w (2 * h) = ∑ v ∈ range (2 * h), (x >>> (w * v)) % 2^w := by
  have e (y : ℕ) : (y &&& (T24.Ang.rep (2 * w) h * (2^w - 1))) % (2^(2 * w) - 1) = ∑ i : Fin h, (y >>> (2 * w * i)) % 2^w := by
    rw [rep_mask (2 * w) w h (by omega), and_lanes y (by omega) h]
    exact fold_add hh _ (fun i => Nat.mod_lt _ (Nat.two_pow_pos w)) big
  have u : T24.Ang.total x w (2 * h) = (x &&& (T24.Ang.rep (2 * w) (2 * h / 2) * (2^w - 1))) % (2^(2 * w) - 1) +
      ((x >>> w) &&& (T24.Ang.rep (2 * w) (2 * h / 2) * (2^w - 1))) % (2^(2 * w) - 1) := rfl
  rw [u, Nat.mul_div_cancel_left h (by decide), e, e, split_two]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_
  · rw [show 2 * w * (i : ℕ) = w * (2 * i) by ring]
  · rw [← Nat.shiftRight_add, show w + 2 * w * (i : ℕ) = w * (2 * i + 1) by ring]

theorem cut_field (x N a w : ℕ) (h : a + w ≤ N) : ((x &&& (2^N - 1)) >>> a) % 2^w = (x >>> a) % 2^w := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases l : t < w
  · rw [decide_eq_true (show a + t < N by omega), Bool.and_true]
  · rw [decide_eq_false l, Bool.false_and, Bool.false_and]

theorem ones_def (n : ℕ) : T24.Ang.ones n = 2^n - 1 := rfl

theorem trace_gen (W : ℕ) (hW : 48 ≤ W) (X : ℕ → ℕ) :
    ((X 0 &&& (T24.Ang.rep W 24 * (2^36 - 1))) + (X 1 &&& (T24.Ang.rep W 24 * (2^36 - 1))) + (X 2 &&& (T24.Ang.rep W 24 * (2^36 - 1))) +
      (X 3 &&& (T24.Ang.rep W 24 * (2^36 - 1))) + (X 4 &&& (T24.Ang.rep W 24 * (2^36 - 1))) + (X 5 &&& (T24.Ang.rep W 24 * (2^36 - 1)))) % (2^W - 1) =
      ∑ l ∈ range 6, ∑ i : Fin 24, (X l >>> (W * i)) % 2^36 := by
  have e (l : ℕ) : (X l &&& (T24.Ang.rep W 24 * (2^36 - 1))) = pl W (Fin.val : Fin 24 → ℕ) fun i => (X l >>> (W * i)) % 2^36 := by
    rw [rep_mask W 36 24 (by omega), and_lanes _ (by omega) 24]
  rw [e, e, e, e, e, e, pl_add, pl_add, pl_add, pl_add, pl_add]
  have b (l : ℕ) (i : Fin 24) : (X l >>> (W * i)) % 2^36 < 2^36 := Nat.mod_lt _ (by decide)
  rw [fold_add (w := 39) (by decide) _ (fun i => by
    have := b 0 i; have := b 1 i; have := b 2 i; have := b 3 i; have := b 4 i; have := b 5 i
    generalize (X 0 >>> (W * i)) % 2^36 = x0 at *
    generalize (X 1 >>> (W * i)) % 2^36 = x1 at *
    generalize (X 2 >>> (W * i)) % 2^36 = x2 at *
    generalize (X 3 >>> (W * i)) % 2^36 = x3 at *
    generalize (X 4 >>> (W * i)) % 2^36 = x4 at *
    generalize (X 5 >>> (W * i)) % 2^36 = x5 at *
    omega) (lt_of_lt_of_le (by decide : 24 * 2^39 < 2^48) (Nat.pow_le_pow_right (by decide) hW))]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, sum_add_distrib]

theorem total_sum : TotalSum := by
  intro P
  constructor
  · rw [total_two _ 17 12 (by decide) (by decide) (by decide)]
    refine sum_congr rfl fun v hv => ?_
    have := mem_range.mp hv
    rw [ones_def, cut_field _ _ _ _ (by omega)]
  · rw [total_two _ 40 22 (by decide) (by decide) (by decide)]
    refine sum_congr rfl fun v hv => ?_
    have := mem_range.mp hv
    rw [ones_def, cut_field _ _ _ _ (by omega), ← Nat.shiftRight_add]; rfl

theorem trace_sum : TraceSum := by
  intro X
  have h := trace_gen 900 (by decide) X
  have d : T24.Ang.DG = T24.Ang.rep 900 24 * (2^36 - 1) := by unfold T24.Ang.DG T24.Ang.M36; rw [om, ones_def]
  rw [d, ones_def, h]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  unfold lan
  rw [show 36 * (24 * (i : ℕ) + i) = 900 * i by ring]
end P24.Ang
