import P24.IndSel

/-! # The rows of the 32 adjacency matrices, moved from distance 32 to distance 36 -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk
open T24.Ind (wid wide packA)

/-- blocks of `s` rows of 32 bits at the distance `36 s` -/
def Bl (s M : ℕ) (f : ℕ → ℕ) : ℕ := L (36*s) M fun b => L 32 s fun j => f (s*b + j)

theorem wid_step (s M c : ℕ) (hs : 0 < s) (f : ℕ → ℕ) (hf : ∀ r, f r < 2^32) (h0 : ∀ r, 768 ≤ r → f r = 0) (hc : c ≤ M) (hc' : 768 ≤ 2*s*c + s)
    (hq : Nat.div 768 (2*s) = c) : wid s (Bl (2*s) M f) = Bl s (2*M) f := by
  let lo : ℕ → ℕ := fun b => L 32 s fun j => f (2*s*b + j)
  let hi : ℕ → ℕ := fun b => L 32 s fun j => f (2*s*b + (s + j))
  have lol (b) : lo b < 2^(32*s) := L_lt fun k _ => hf _
  have hil (b) : hi b < 2^(32*s) := L_lt fun k _ => hf _
  have hi0 (b) (hb : c ≤ b) : hi b = 0 := by
    show L 32 s _ = 0
    rw [L_congr (g := fun _ => 0) fun k _ => h0 _ ?_]
    · simp [L]
    · calc 768 ≤ 2*s*c + s := hc'
        _ ≤ 2*s*b + (s + k) := by have := Nat.mul_le_mul_left (2*s) hb; omega
  have e0 : Bl (2*s) M f = L (72*s) M fun b => lo b + 2^(32*s) * hi b := by
    unfold Bl; rw [show 36*(2*s) = 72*s by ring]
    refine L_congr fun b _ => ?_
    rw [two_mul, L_split, ← two_mul]
  have q1 : 2^(32*s) * 2^(32*s) = 2^(64*s) := by rw [← pow_add]; congr 1; ring
  have q2 : 2^(64*s) ≤ 2^(72*s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p1 := Nat.two_pow_pos (32*s)
  have lt1 (b) : lo b + 2^(32*s) * hi b < 2^(72*s) := by
    have a := lol b; have b' := hil b
    calc _ < 2^(32*s) + 2^(32*s) * hi b := by omega
      _ = 2^(32*s) * (hi b + 1) := by ring
      _ ≤ 2^(32*s) * 2^(32*s) := Nat.mul_le_mul_left _ b'
      _ ≤ _ := q1.trans_le q2
  have lt2 : (2^(32*s) - 1) * 2^(32*s) < 2^(72*s) := by
    calc _ < 2^(32*s) * 2^(32*s) := Nat.mul_lt_mul_of_pos_right (by omega) p1
      _ ≤ _ := q1.trans_le q2
  have mask : ((2^(32*s) - 1) <<< (32*s)) * T24.Ind.rep (72*s) c = L (72*s) M fun b => if b < c then (2^(32*s) - 1) * 2^(32*s) else 0 := by
    rw [rep_L _ _ (by omega), mul_comm, L_mul, Nat.shiftLeft_eq, ← L_ext hc]; exact L_congr fun _ _ => one_mul _
  have w : wid s (Bl (2*s) M f) = Bl (2*s) M f + (Bl (2*s) M f &&& (((2^(32*s) - 1) <<< (32*s)) * T24.Ind.rep (72*s) (Nat.div 768 (2*s)))) * (2^(4*s) - 1) := rfl
  rw [w, hq, mask, e0, L_and (fun b _ => lt1 b) (fun b _ => by split_ifs <;> [exact lt2; exact Nat.two_pow_pos _])]
  have an (b) : ((lo b + 2^(32*s) * hi b) &&& if b < c then (2^(32*s) - 1) * 2^(32*s) else 0) = 2^(32*s) * hi b := by
    split_ifs with h
    · have m : (2^(32*s) - 1) * 2^(32*s) = (2^(32*s) - 1) <<< (32*s) := (Nat.shiftLeft_eq _ _).symm
      apply Nat.eq_of_testBit_eq; intro t
      rw [m, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, add_comm (lo b), Nat.testBit_two_pow_mul_add _ (lol b), Nat.testBit_two_pow_mul]
      by_cases c1 : t < 32*s
      · have : ¬ (32*s ≤ t) := by omega
        simp [this]
      · have c2 : 32*s ≤ t := by omega
        rw [if_neg c1]
        by_cases c3 : t - 32*s < 32*s
        · simp [c2, c3]
        · have : (hi b).testBit (t - 32*s) = false := Nat.testBit_lt_two_pow ((hil b).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this]
    · rw [Nat.and_zero, hi0 b (by omega), mul_zero]
  rw [L_congr fun b _ => an b, L_mul, L_add]
  unfold Bl
  have r := L_reg (36*s) 2 M (fun b => L 32 s fun j => f (s*b + j))
  rw [← r, show 36*s*2 = 72*s by ring]
  refine L_congr fun b _ => ?_
  have p4 : 2^(36*s) = 2^(32*s) * 2^(4*s) := by rw [← pow_add]; congr 1; ring
  have p5 := Nat.two_pow_pos (4*s)
  have l0 : (L 32 s fun j => f (s*(2*b+0) + j)) = lo b := L_congr fun j _ => by congr 1; ring
  have l1 : (L 32 s fun j => f (s*(2*b+1) + j)) = hi b := L_congr fun j _ => by congr 1; ring
  have : L (36*s) 2 (fun j => L 32 s fun j_1 => f (s*(2*b+j) + j_1)) = lo b + 2^(36*s) * hi b := by
    rw [show (2:ℕ) = 1 + 1 from rfl, L_split]
    simp only [L, sum_range_one, mul_zero, pow_zero, mul_one]
    rw [← l0, ← l1]; rfl
  rw [this, p4]
  obtain ⟨m, hm⟩ : ∃ m, 2^(4*s) = m + 1 := ⟨2^(4*s) - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel]; ring

theorem wide_eq (f : ℕ → ℕ) (hf : ∀ r, f r < 2^32) (h0 : ∀ r, 768 ≤ r → f r = 0) : wide (L 32 768 f) = L 36 768 f := by
  have ext (w : ℕ) : L w 768 f = L w 1024 f := by
    rw [L_ext (show 768 ≤ 1024 by norm_num)]
    exact L_congr fun k _ => by split_ifs with h <;> [rfl; exact (h0 k (by omega)).symm]
  have e (x : ℕ) : wide x = wid 1 (wid 2 (wid 4 (wid 8 (wid 16 (wid 32 (wid 64 (wid 128 (wid 256 ((x &&& (2^16384 - 1)) + ((x >>> 16384) <<< 18432)))))))))) := rfl
  have first : (L 32 768 f &&& (2^16384 - 1)) + ((L 32 768 f >>> 16384) <<< 18432) = Bl 512 2 f := by
    have s : L 32 768 f = L 32 512 f + 2^16384 * L 32 512 fun k => f (512 + k) := by
      rw [ext, show 1024 = 512 + 512 from rfl, L_split]
    have l : L 32 512 f < 2^16384 := L_lt (w := 32) (n := 512) fun k _ => hf _
    rw [s, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt l,
      zero_add, Nat.shiftLeft_eq]
    unfold Bl
    rw [show (2:ℕ) = 1 + 1 from rfl, L_split]
    simp only [L, sum_range_one, mul_zero, pow_zero, mul_one, zero_add]
    rw [mul_comm]
  rw [e, first]
  rw [wid_step 256 2 1 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 128 4 3 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 64 8 6 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 32 16 12 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 16 32 24 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 8 64 48 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 4 128 96 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 2 256 192 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [wid_step 1 512 384 (by norm_num) f hf h0 (by norm_num) (by norm_num) (by norm_num)]
  rw [ext 36]; unfold Bl
  exact L_congr fun b _ => by simp [L]

/-- row `i` of the packed matrix `A` -/
def row (A i : ℕ) : ℕ := (A >>> (32*i)) % 2^32
theorem row_lt (A i : ℕ) : row A i < 2^32 := Nat.mod_lt _ (by norm_num)
theorem row_zero (i : ℕ) : row 0 i = 0 := by unfold row; rw [Nat.zero_shiftRight, Nat.zero_mod]
/-- all rows of the block -/
def rws (As : List ℕ) (r : ℕ) : ℕ := row (As.getD (r / 24) 0) (r % 24)
theorem wide_rows {As : List ℕ} (h32 : As.length ≤ 32) (hA : ∀ A ∈ As, A < 2^768) : wide (packA As) = L 36 768 (rws As) := by
  have out (r) (h : 768 ≤ r) : rws As r = 0 := by
    unfold rws; rw [List.getD_eq_default _ _ (by omega), row_zero]
  have lt (g : ℕ) : As.getD g 0 < 2^768 := by
    rcases lt_or_ge g As.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact hA _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]; positivity
  have : packA As = L 32 768 (rws As) := by
    have a := list_L 768 (fun x => x) As
    have b : packA As = L 768 As.length fun g => As.getD g 0 := a
    rw [b, L_ext h32, show 768 = 24 * 32 from rfl, ← L_reg 32 24 32]
    refine L_congr fun g _ => ?_
    have c : (if g < As.length then As.getD g 0 else 0) = As.getD g 0 := by
      split_ifs with h
      · rfl
      · rw [List.getD_eq_default _ _ (by omega)]
    rw [c]
    conv_lhs => rw [lanes_of (x := As.getD g 0) (w := 32) (n := 24) (lt g)]
    refine L_congr fun j hj => ?_
    unfold rws row; rw [show (24*g+j)/24 = g by omega, show (24*g+j)%24 = j by omega]
  rw [this, wide_eq (rws As) (fun r => row_lt _ _) out]
end P24.Ind
