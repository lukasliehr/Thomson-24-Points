import P24.FaceBulkY
/-!
# The 91125 lanes of one face: general lemmas

Lane `b + 27 (i_1 + 15 (i_2 + 15 i_3))` belongs to the Bernstein coefficient `b` of the cell `(i_1, i_2, i_3)`.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
theorem ln_splitF (w m n : ℕ) (f : ℕ → ℕ) : ln w (m * n) f = ∑ i ∈ range n, ln w m (fun e => f (m * i + e)) * 2^(w * m * i) := by
  induction n with
  | zero => simp [ln]
  | succ n ih =>
    rw [sum_range_succ, ← ih, ln, mul_add, mul_one, sum_range_add, ← ln]
    congr 1
    rw [ln, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
/-- number of lanes -/
def nn : ℕ := 27 * 15 * 15 * 15
theorem nn_eq : 91125 = nn := by norm_num [nn]
/-- lanes with four indices -/
def L4 (f : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ := ln 72 nn fun e => f (e % 27) (e / 27 % 15) (e / 405 % 15) (e / 6075)
def ix (b i1 i2 i3 : ℕ) : ℕ := b + 27 * (i1 + 15 * (i2 + 15 * i3))
theorem ix_lt {b i1 i2 i3 : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) : ix b i1 i2 i3 < nn := by unfold ix nn; omega
theorem ix_dig {b i1 i2 i3 : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) :
    ix b i1 i2 i3 % 27 = b ∧ ix b i1 i2 i3 / 27 % 15 = i1 ∧ ix b i1 i2 i3 / 405 % 15 = i2 ∧ ix b i1 i2 i3 / 6075 = i3 := by unfold ix; omega
theorem L4_sum (f : ℕ → ℕ → ℕ → ℕ → ℕ) : L4 f = ∑ i3 ∈ range 15, (∑ i2 ∈ range 15, (∑ i1 ∈ range 15, (∑ b ∈ range 27, f b i1 i2 i3 * 2^(72 * b)) * 2^(1944 * i1)) * 2^(29160 * i2)) * 2^(437400 * i3) := by
  rw [L4, nn, ln_splitF]
  refine sum_congr rfl fun i3 h3 => ?_
  rw [ln_splitF]
  refine congrArg₂ (· * ·) (sum_congr rfl fun i2 h2 => ?_) rfl
  rw [ln_splitF]
  refine congrArg₂ (· * ·) (sum_congr rfl fun i1 h1 => ?_) rfl
  refine congrArg₂ (· * ·) (sum_congr rfl fun b hb => ?_) rfl
  rw [mem_range] at h1 h2 h3 hb
  have e : 27 * 15 * 15 * i3 + (27 * 15 * i2 + (27 * i1 + b)) = ix b i1 i2 i3 := by unfold ix; ring
  obtain ⟨a1, a2, a3, a4⟩ := ix_dig hb h1 h2 h3
  beta_reduce
  rw [e, a1, a2, a3, a4]
/-- the bits of a mask of lanes -/
theorem and_lnF {w c n : ℕ} (hw : 0 < w) (hc : c ≤ w) (N s : ℕ) : (N >>> s) &&& (ln w n (fun _ => 1) * (2^c - 1)) = ln w n fun e => N / 2^(w * e + s) % 2^c := by
  have pc : 0 < 2^c := by positivity
  have cw : 2^c ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hc
  rw [ln_mul]
  refine Nat.eq_of_testBit_eq fun t => ?_
  obtain ⟨e, r, hr, rfl⟩ : ∃ e r, r < w ∧ t = w * e + r := ⟨t / w, t % w, Nat.mod_lt _ hw, (Nat.div_add_mod _ _).symm⟩
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  rcases lt_or_ge e n with he | he
  · rw [ln_bit hw (fun e _ => by omega) he hr, ln_bit hw (fun e _ => (Nat.mod_lt _ pc).trans_le cw) he hr, one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, show s + (w * e + r) = r + (w * e + s) by ring, Bool.and_comm]
  · have p : 2^(w * n) ≤ 2^(w * e + r) := Nat.pow_le_pow_right (by norm_num) (by have := Nat.mul_le_mul_left w he; omega)
    rw [Nat.testBit_lt_two_pow ((ln_lt (n := n) fun e _ => by omega).trans_le p), Nat.testBit_lt_two_pow ((ln_lt (n := n) fun e _ => (Nat.mod_lt _ pc).trans_le cw).trans_le p), Bool.and_false]
theorem JJ_eq : JJ = ln 72 nn fun _ => 1 := by
  rw [JJ, nn_eq, ones_eq (by norm_num), ln]; exact sum_congr rfl fun e _ => (one_mul _).symm
/-! ### Copies -/
def P3 (w : ℕ) : ℕ := ∑ k ∈ range 3, 2^(w * k)
def P15 (w : ℕ) : ℕ := ∑ k ∈ range 15, 2^(w * k)
theorem r3_eq (w x : ℕ) : r3 w x = x * P3 w := by
  rw [r3, P3]; simp only [r_add, r_mul, r_shl, sum_range_succ, sum_range_zero]
  rw [mul_comm 2 w]; ring
theorem r5_eq (w x : ℕ) : r5 w x = x * ∑ k ∈ range 5, 2^(w * k) := by
  rw [r5]; simp only [r_add, r_mul, r_shl, sum_range_succ, sum_range_zero]
  rw [mul_comm 2 w, mul_comm 3 w, mul_comm 4 w]; ring
theorem r15_eq (w x : ℕ) : r15 w x = x * P15 w := by
  rw [r15, r5_eq, r3_eq, P3, P15, r_mul]
  simp only [pow_mul, mul_comm 3 w]
  generalize 2^w = z
  simp only [sum_range_succ, sum_range_zero]; ring
theorem rec_sum (f : ℕ → ℕ) (n : ℕ) : (Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.add ih (f i)) n : ℕ) = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem spr_eq (y sb si : ℕ) : spr y sb si = ∑ i ∈ range 15, ∑ b ∈ range 3, l72 y (3 * i + b) * 2^(72 * (sb * b + si * i)) := by
  have e (i b : ℕ) : Nat.shiftLeft (Nat.land (Nat.shiftRight y (Nat.mul 72 (Nat.add (Nat.mul 3 i) b))) 4722366482869645213695) (Nat.mul 72 (Nat.add (Nat.mul sb b) (Nat.mul si i))) =
      l72 y (3 * i + b) * 2^(72 * (sb * b + si * i)) := by
    rw [r_shl, r_and, and_m72, r_shr, Nat.shiftRight_eq_div_pow]; rfl
  rw [spr, rec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rec_sum]
  exact sum_congr rfl fun b _ => e i b
theorem sum27 (z : ℕ) (g : ℕ → ℕ) : ∑ b ∈ range 27, g (b % 3) * z^b = (∑ b ∈ range 3, g b * z^b) * (∑ k ∈ range 3, (z^3)^k) * ∑ k ∈ range 3, (z^9)^k := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceMod]; ring
theorem sum27' (z : ℕ) (g : ℕ → ℕ) : ∑ b ∈ range 27, g (b / 3 % 3) * z^b = (∑ b ∈ range 3, g b * (z^3)^b) * (∑ k ∈ range 3, z^k) * ∑ k ∈ range 3, (z^9)^k := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceMod, Nat.reduceDiv]; ring
theorem sum27'' (z : ℕ) (g : ℕ → ℕ) : ∑ b ∈ range 27, g (b / 9) * z^b = (∑ b ∈ range 3, g b * (z^9)^b) * (∑ k ∈ range 3, z^k) * ∑ k ∈ range 3, (z^3)^k := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceDiv]; ring
theorem P3_eq (z k : ℕ) (w : ℕ) (h : w = 72 * k) : P3 w = ∑ j ∈ range 3, ((2^72)^k)^j := by
  subst h; exact sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_assoc]
theorem ax1_eq (y : ℕ) : ax1 y = L4 fun b i1 _ _ => l72 y (3 * i1 + b % 3) := by
  rw [L4_sum, ax1, r15_eq, r15_eq, r3_eq, r3_eq, ← mul_sum, ← mul_sum]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) rfl
  have s (i1 : ℕ) := sum27 (2^72) fun b => l72 y (3 * i1 + b)
  simp only [← pow_mul 2 72] at s
  simp only [s]
  rw [spr_eq, sum_mul, sum_mul]
  refine sum_congr rfl fun i1 _ => ?_
  rw [P3_eq 0 3 216 rfl, P3_eq 0 9 648 rfl]
  simp only [← pow_mul]
  have : ∑ b ∈ range 3, l72 y (3 * i1 + b) * 2^(72 * (1 * b + 27 * i1)) = (∑ b ∈ range 3, l72 y (3 * i1 + b) * 2^(72 * b)) * 2^(1944 * i1) := by
    rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [this]; ring
theorem ax2_eq (y : ℕ) : ax2 y = L4 fun b _ i2 _ => l72 y (3 * i2 + b / 3 % 3) := by
  rw [L4_sum, ax2, r15_eq, r15_eq, r3_eq, r3_eq, ← mul_sum]
  refine congrArg₂ (· * ·) ?_ rfl
  have s (i2 : ℕ) := sum27' (2^72) fun b => l72 y (3 * i2 + b)
  simp only [← pow_mul 2 72, ← mul_sum] at s ⊢
  simp only [s]
  rw [spr_eq, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun i2 _ => ?_
  rw [P3_eq 0 1 72 rfl, P3_eq 0 9 648 rfl]
  simp only [← pow_mul]
  have : ∑ b ∈ range 3, l72 y (3 * i2 + b) * 2^(72 * (3 * b + 405 * i2)) = (∑ b ∈ range 3, l72 y (3 * i2 + b) * 2^(72 * (3 * b))) * 2^(29160 * i2) := by
    rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [this, P15]; simp only [mul_one, one_mul, ← mul_assoc, Nat.reduceMul]; ring
theorem ax3_eq (y : ℕ) : ax3 y = L4 fun b _ _ i3 => l72 y (3 * i3 + b / 9) := by
  rw [L4_sum, ax3, r15_eq, r15_eq, r3_eq, r3_eq]
  have s (i3 : ℕ) := sum27'' (2^72) fun b => l72 y (3 * i3 + b)
  simp only [← pow_mul 2 72, ← mul_sum] at s ⊢
  simp only [s]
  rw [spr_eq, sum_mul, sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun i3 _ => ?_
  rw [P3_eq 0 1 72 rfl, P3_eq 0 3 216 rfl]
  simp only [← pow_mul]
  have : ∑ b ∈ range 3, l72 y (3 * i3 + b) * 2^(72 * (9 * b + 6075 * i3)) = (∑ b ∈ range 3, l72 y (3 * i3 + b) * 2^(72 * (9 * b))) * 2^(437400 * i3) := by
    rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [this, P15, P15]; simp only [mul_one, one_mul, ← mul_assoc, Nat.reduceMul]; ring
/-! ### Blocks of cells -/
theorem rp_eq (w x i j : ℕ) (hj : j ≤ 15) : rp w x i j = x * ∑ k ∈ range 15, (if i ≤ k ∧ k < j then 1 else 0) * 2^(w * k) := by
  have e : rp w x i j = ∑ k ∈ range (j - i), x * 2^(w * (i + k)) := by
    rw [rp, r_sub]
    induction (j - i) with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih]; show Nat.add (Nat.shiftLeft x (Nat.mul w (Nat.add i n))) _ = _; rw [r_add, r_shl, r_mul, r_add, add_comm]
  rw [e, mul_sum]
  have : ∑ k ∈ range 15, x * ((if i ≤ k ∧ k < j then 1 else 0) * 2^(w * k)) = ∑ k ∈ Ico i j, x * 2^(w * k) := by
    rw [← sum_subset (s₁ := Ico i j) (fun k hk => by rw [mem_Ico] at hk; exact mem_range.mpr (by omega)) (fun k _ hk => by rw [mem_Ico] at hk; rw [if_neg hk]; simp)]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_Ico.mp hk), one_mul]
  rw [this, sum_Ico_eq_sum_range]
theorem prod4 (n1 n2 n3 n4 : ℕ) (A B C D E F G : ℕ → ℕ) : ∑ c ∈ range n1, (∑ b ∈ range n2, (∑ a ∈ range n3, (∑ d ∈ range n4, A a * (B b * C c) * D d) * E a) * F b) * G c =
    (∑ d ∈ range n4, D d) * (∑ a ∈ range n3, A a * E a) * (∑ b ∈ range n2, B b * F b) * (∑ c ∈ range n1, C c * G c) := by
  have s1 (b c : ℕ) : ∑ a ∈ range n3, (∑ d ∈ range n4, A a * (B b * C c) * D d) * E a = (∑ d ∈ range n4, D d) * (∑ a ∈ range n3, A a * E a) * (B b * C c) := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun a _ => by rw [← mul_sum]; ring
  have s2 (c : ℕ) : ∑ b ∈ range n2, (∑ a ∈ range n3, (∑ d ∈ range n4, A a * (B b * C c) * D d) * E a) * F b = (∑ d ∈ range n4, D d) * (∑ a ∈ range n3, A a * E a) * (∑ b ∈ range n2, B b * F b) * C c := by
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun b _ => by rw [s1]; ring
  rw [mul_sum]; exact sum_congr rfl fun c _ => by rw [s2]; ring
theorem rect_eq {i1 j1 i2 j2 i3 j3 : ℕ} (h1 : j1 ≤ 15) (h2 : j2 ≤ 15) (h3 : j3 ≤ 15) : rect i1 j1 i2 j2 i3 j3 =
    L4 fun _ a b c => if (i1 ≤ a ∧ a < j1) ∧ (i2 ≤ b ∧ b < j2) ∧ (i3 ≤ c ∧ c < j3) then 1 else 0 := by
  rw [L4_sum, rect, rp_eq _ _ _ _ h1, rp_eq _ _ _ _ h2, rp_eq _ _ _ _ h3, J27, ones_eq (by norm_num)]
  have m (a b c : ℕ) : (if (i1 ≤ a ∧ a < j1) ∧ (i2 ≤ b ∧ b < j2) ∧ (i3 ≤ c ∧ c < j3) then 1 else 0) =
      (if i1 ≤ a ∧ a < j1 then 1 else 0) * ((if i2 ≤ b ∧ b < j2 then 1 else 0) * (if i3 ≤ c ∧ c < j3 then 1 else 0)) := by
    by_cases p : i1 ≤ a ∧ a < j1 <;> by_cases q : i2 ≤ b ∧ b < j2 <;> by_cases r : i3 ≤ c ∧ c < j3 <;> simp [p, q, r]
  simp only [m]
  exact (prod4 _ _ _ _ (fun a => if i1 ≤ a ∧ a < j1 then 1 else 0) (fun b => if i2 ≤ b ∧ b < j2 then 1 else 0) (fun c => if i3 ≤ c ∧ c < j3 then 1 else 0) _ _ _ _).symm
end P24.PriceCalc
