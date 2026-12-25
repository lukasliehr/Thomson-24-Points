import P24.IndLane

/-! # The operations of the program on slots of 72 bits -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset P24.Walk
open T24.Ind (NS NG TOP M0 mn mk71 grp st se s0)

/-- number of slots -/
abbrev NN : ℕ := 9216
/-- numbers in slots -/
def sl (f : ℕ → ℕ) : ℕ := L 72 NN f
theorem sl_congr {f g : ℕ → ℕ} (h : ∀ k < NN, f k = g k) : sl f = sl g := L_congr h
theorem sl_add (f g : ℕ → ℕ) : sl f + sl g = sl fun k => f k + g k := L_add _ _ _ _
theorem sl_mul (f : ℕ → ℕ) (c : ℕ) : sl f * c = sl fun k => f k * c := L_mul _ _ _ _
theorem sl_sub {f g : ℕ → ℕ} (h : ∀ k < NN, g k ≤ f k) : sl f - sl g = sl fun k => f k - g k := L_sub h
theorem sl_and {f g : ℕ → ℕ} (hf : ∀ k < NN, f k < 2^72) (hg : ∀ k < NN, g k < 2^72) : sl f &&& sl g = sl fun k => f k &&& g k := L_and hf hg
theorem sl_shl (f : ℕ → ℕ) (c : ℕ) : sl f <<< c = sl fun k => f k * 2^c := L_shl _ _ _ _

theorem oa (a b : ℕ) : Nat.add a b = a + b := rfl
theorem os (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem om (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem on (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem oo (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem ol (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem or' (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem od (a b : ℕ) : Nat.div a b = a / b := rfl
theorem op (a b : ℕ) : Nat.pow a b = a ^ b := rfl

theorem NS_eq : NS = sl fun _ => 1 := by unfold NS; exact rep_L 72 9216 (by decide)
theorem TOP_eq : TOP = sl fun _ => 2^71 := by
  unfold TOP; rw [ol, NS_eq, sl_shl]; exact sl_congr fun _ _ => one_mul _
theorem M0_eq : M0 = sl fun _ => 2^71 + 2^62 := by
  unfold M0; rw [oa, ol, TOP_eq, NS_eq, sl_shl, sl_add]; exact sl_congr fun _ _ => by rw [one_mul]

/-- the lanewise minimum -/
theorem mn_eq {m v : ℕ → ℕ} (hm : ∀ k < NN, m k < 2^71) (hv : ∀ k < NN, v k < 2^71) :
    mn (sl fun k => 2^71 + m k) (sl v) = sl fun k => 2^71 + min (m k) (v k) := by
  have e (M V : ℕ) : mn M V = M - ((M - V) &&& (((M - V) &&& TOP) - (((M - V) &&& TOP) >>> 71))) := by
    unfold mn mk71; generalize TOP = t; rfl
  let b : ℕ → ℕ := fun k => if v k ≤ m k then 1 else 0
  have d72 (k) (hk : k < NN) : 2^71 + m k - v k < 2^72 := by have := hm k hk; omega
  have b1 (k) : b k ≤ 1 := by show (if _ then 1 else 0) ≤ 1; split_ifs <;> omega
  have t : ((sl fun k => 2^71 + m k - v k) &&& TOP) = sl fun k => b k * 2^71 := by
    rw [TOP_eq, sl_and d72 (fun _ _ => by norm_num)]
    refine sl_congr fun k hk => ?_
    have h1 := hm k hk; have h2 := hv k hk
    show (2^71 + m k - v k) &&& 2^71 = (if v k ≤ m k then 1 else 0) * 2^71
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · rw [show (2^71 + m k - v k) / 2^71 = 1 by omega]; rfl
    · rw [show (2^71 + m k - v k) / 2^71 = 0 by omega]; rfl
  have s : (sl fun k => b k * 2^71) >>> 71 = sl b := by
    rw [← sl_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 71)]
  rw [e, sl_sub (f := fun k => 2^71 + m k) (g := v) (fun k hk => by have := hv k hk; omega), t, s,
    sl_sub (f := fun k => b k * 2^71) (g := b) (fun k _ => Nat.le_mul_of_pos_right _ (by norm_num)),
    sl_and d72 (fun k _ => by have := b1 k; omega), sl_sub]
  · refine sl_congr fun k hk => ?_
    have h1 := hm k hk; have h2 := hv k hk
    show 2^71 + m k - ((2^71 + m k - v k) &&& ((if v k ≤ m k then 1 else 0) * 2^71 - (if v k ≤ m k then 1 else 0))) = _
    split_ifs with h
    · rw [one_mul, Nat.and_two_pow_sub_one_eq_mod, min_eq_right h]; omega
    · rw [zero_mul, Nat.zero_sub, Nat.and_zero, min_eq_left (by omega), Nat.sub_zero]
  · intro k hk
    refine Nat.and_le_left.trans (Nat.sub_le _ _)

/-- a group of rows; it has no effect in the lanes where `i` is positive -/
theorem grp_eq {m g i : ℕ → ℕ} (hm : ∀ k < NN, m k ≤ 2^62) (hg : ∀ k < NN, g k < 2^62) (hi : ∀ k < NN, i k ≤ 3) :
    grp (sl fun k => 2^71 + m k) (sl fun k => 2^71 + g k) (sl i) = sl fun k => 2^71 + min (m k) (g k + i k * 2^62) := by
  have e (M G I : ℕ) : grp M G I = mn M ((G - TOP) + (I <<< 62)) := by unfold grp; generalize TOP = t; rfl
  rw [e, TOP_eq, sl_sub (fun k _ => by omega), sl_shl, sl_add]
  have : (sl fun k => 2^71 + g k - 2^71 + i k * 2^62) = sl fun k => g k + i k * 2^62 := sl_congr fun k _ => by rw [Nat.add_sub_cancel_left]
  rw [this, mn_eq (fun k hk => (hm k hk).trans_lt (by norm_num)) (fun k hk => ?_)]
  have := hg k hk; have := hi k hk
  calc g k + i k * 2^62 < 2^62 + 3 * 2^62 := by omega
    _ < 2^71 := by norm_num

/-- the value of a row -/
def vr (c : ℕ) (a : ℕ → ℕ) (y : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := c + y 0 k * a 0 + y 1 k * a 1 + y 2 k * a 2 + y 3 k * a 3 + y 4 k * a 4 + y 5 k * a 5
theorem lin_eq (c : ℕ) (a : ℕ → ℕ) (y : ℕ → ℕ → ℕ) :
    s0 c (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) = sl (vr c a y) := by
  have e (Y1 Y2 Y3 Y4 Y5 Y6 : ℕ) : s0 c (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6 = NS * c + Y1 * a 0 + Y2 * a 1 + Y3 * a 2 + Y4 * a 3 + Y5 * a 4 + Y6 * a 5 := by
    unfold s0; generalize NS = n; rfl
  rw [e, NS_eq]; simp only [sl_mul, sl_add, one_mul]; rfl
theorem linE_eq (c g : ℕ) (a : ℕ → ℕ) (y : ℕ → ℕ → ℕ) (x : ℕ → ℕ) :
    T24.Ind.e0 c g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) = sl fun k => vr c a y k + x k * g := by
  have e (Y1 Y2 Y3 Y4 Y5 Y6 X : ℕ) : T24.Ind.e0 c g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6 X = NS * c + X * g + Y1 * a 0 + Y2 * a 1 + Y3 * a 2 + Y4 * a 3 + Y5 * a 4 + Y6 * a 5 := by
    unfold T24.Ind.e0; generalize NS = n; rfl
  rw [e, NS_eq]; simp only [sl_mul, sl_add, one_mul]; exact sl_congr fun k _ => by unfold vr; ring
theorem st_mn (c : ℕ) (a : ℕ → ℕ) (Y1 Y2 Y3 Y4 Y5 Y6 M : ℕ) : st c (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6 M = mn M (s0 c (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6) := by
  unfold st s0; generalize NS = n; rfl
theorem se_mn (c g : ℕ) (a : ℕ → ℕ) (Y1 Y2 Y3 Y4 Y5 Y6 X M : ℕ) : se c g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6 X M = mn M (T24.Ind.e0 c g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) Y1 Y2 Y3 Y4 Y5 Y6 X) := by
  unfold se T24.Ind.e0; generalize NS = n; rfl
end P24.Ind
