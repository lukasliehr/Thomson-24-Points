import P24.PriceCell
import P24.PriceAreaS
import P24.FaceBulkDef
import P24.PriceCw
import P24.PriceCell0
import P24.PriceCell1
import P24.PriceCell2
import P24.PriceCell3
import P24.PriceCell4
import P24.PriceCell5
import P24.PriceCell6
import P24.PriceCell7
import P24.PriceCell8
/-!
# Soundness of all cells
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.CaseGeometry P24.Curv

/-! ### The lanes of one entry -/
theorem and_ln {w n : ℕ} (hw : 0 < w) (X c : ℕ) (hc : c < 2^w) : X &&& ln w n (fun _ => c) = ln w n fun b => (X / 2^(w * b) % 2^w) &&& c := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and]
  have dl : ∀ e < n, (X / 2^(w * e) % 2^w) &&& c < 2^w := fun e _ => Nat.and_lt_two_pow _ hc
  rcases lt_or_ge (i / w) n with h | h
  · have hr := Nat.mod_lt i hw
    have e := Nat.div_add_mod i w
    rw [← e, ln_bit hw (fun _ _ => hc) h hr, ln_bit hw dl h hr, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [hr, decide_true, Bool.true_and]
    rw [Nat.add_comm (i % w)]
  · have i1 : 2^(w * n) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hw).mp h)
    rw [Nat.testBit_lt_two_pow ((ln_lt fun _ _ => hc).trans_le i1), Nat.testBit_lt_two_pow ((ln_lt dl).trans_le i1), Bool.and_false]
theorem cut27 (X k : ℕ) : cut X J27 k = ln 72 27 fun b => e24 X b k := by
  have h : Nat.mul J27 16777215 = ln 72 27 fun _ => 2^24 - 1 := by
    rw [show (fun _ : ℕ => 2^24 - 1) = fun _ => 1 * (2^24 - 1) from funext fun _ => (one_mul _).symm, ← ln_mul, r_mul, J27, ones_eq (by norm_num)]
    simp only [ln, one_mul]; exact congrArg _ (by norm_num)
  rw [cut, h, r_and, r_shr, r_mul, and_ln (by norm_num) _ _ (by norm_num)]
  refine ln_congr fun b _ => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num)), e24, Nat.add_comm (24 * k)]
/-- the entry in the block `j` -/
def ble (X : List (List (List ℕ))) (i1 i2 i3 : ℕ) : ℕ → ℕ
  | 0 => ent X i1 i2 i3
  | 1 => ent X i3 i1 i2
  | _ => ent X i2 i3 i1
theorem ln_split (w n m : ℕ) (f : ℕ → ℕ) : ln w (n + m) f = ln w n f + ln w m (fun e => f (n + e)) * 2^(w * n) := by
  rw [ln, sum_range_add, ln, ln, sum_mul]; congr 1
  exact sum_congr rfl fun e _ => by rw [mul_add, pow_add]; ring
theorem ln3 (w n : ℕ) (f : ℕ → ℕ) : ln w (n + (n + n)) f = ln w n f + (ln w n (fun e => f (n + e)) * 2^(w * n) + ln w n (fun e => f (n + (n + e))) * 2^(w * (n + n))) := by
  rw [ln_split, ln_split, add_mul, mul_assoc, ← pow_add, ← mul_add]
theorem cu3_aux (X : List (List (List ℕ))) (i1 i2 i3 : ℕ) {a b : ℕ} (ha : a = 72 * 27) (hb : b = 72 * (27 + 27)) :
    Nat.add (cut (ent X i1 i2 i3) J27 0) (Nat.add (Nat.shiftLeft (cut (ent X i3 i1 i2) J27 1) a) (Nat.shiftLeft (cut (ent X i2 i3 i1) J27 2) b)) =
      ln 72 (27 + (27 + 27)) fun β => e24 (ble X i1 i2 i3 (β / 27)) (β % 27) (β / 27) := by
  rw [cut27, cut27, cut27, r_add, r_add, r_shl, r_shl, ln3, ha, hb]
  refine congrArg₂ _ (ln_congr fun b hb => ?_) (congrArg₂ _ (congrArg₂ _ (ln_congr fun b hb => ?_) rfl) (congrArg₂ _ (ln_congr fun b hb => ?_) rfl))
  · rw [show b / 27 = 0 by omega, show b % 27 = b by omega]; rfl
  · rw [show (27 + b) / 27 = 1 by omega, show (27 + b) % 27 = b by omega]; rfl
  · rw [show (27 + (27 + b)) / 27 = 2 by omega, show (27 + (27 + b)) % 27 = b by omega]; rfl
theorem cu3_ln (X : List (List (List ℕ))) (i1 i2 i3 : ℕ) : cu3 X i1 i2 i3 = ln 72 81 fun β => e24 (ble X i1 i2 i3 (β / 27)) (β % 27) (β / 27) :=
  cu3_aux X i1 i2 i3 (by norm_num) (by norm_num)

/-! ### Rows -/
theorem row_get {X Y : List (List (List ℕ))} {i2 i3 : ℕ} : ∀ (l : List Ce) (i : ℕ), rowOK X Y i2 i3 l i = true → ∀ k, i ≤ k → k < 15 → ∃ c, exm k i2 i3 = true ∨ cellOK X Y k i2 i3 c = true
  | [], i, h, k, a, b => by
    have : i = 15 := r_beq.mp h
    omega
  | c :: l, i, h, k, a, b => by
    have h' := r_bt.mp (show PC.bt (orb (exm i i2 i3) (cellOK X Y i i2 i3 c)) (rowOK X Y i2 i3 l (Nat.succ i)) = true from h)
    rcases eq_or_lt_of_le a with e | e
    · exact ⟨c, e ▸ r_orb.mp h'.1⟩
    · exact row_get l _ h'.2 k e b
theorem rows : Seg 0 225 (RowC tX tY) :=
  rows0.trans (rows1.trans (rows2.trans (rows3.trans (rows4.trans (rows5.trans (rows6.trans (rows7.trans rows8)))))))
theorem cell_get {i1 i2 i3 : ℕ} (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) (he : exm i1 i2 i3 = false) : ∃ c, cellOK tX tY i1 i2 i3 c = true := by
  obtain ⟨r, hr⟩ := rows (i2 + 15 * i3) (Nat.zero_le _) (by omega)
  rw [show (i2 + 15 * i3) % 15 = i2 by omega, show (i2 + 15 * i3) / 15 = i3 by omega] at hr
  obtain ⟨c, hc⟩ := row_get r 0 hr i1 (Nat.zero_le _) h1
  rcases hc with hc | hc
  · rw [he] at hc; exact absurd hc (by decide)
  · exact ⟨c, hc⟩
theorem ch_lt : ∀ i < 15, cen i + hal i < 40000 := by decide +kernel
theorem exm_rot (a b c : ℕ) : exm a b c = exm b c a := by
  unfold exm
  cases Nat.ble a 4 <;> cases Nat.ble b 4 <;> cases Nat.ble c 4 <;> rfl
/-- the three blocks of one cell -/
theorem cell_blk {i1 i2 i3 : ℕ} (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) (he : exm i1 i2 i3 = false) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    0 < Dl (un i1 (x 0)) (un i2 (x 1)) (un i3 (x 2)) ∧ ∀ j < 3,
      ∑ b ∈ range 27, wB x (jt j b) * (e24 (ble tX i1 i2 i3 j) b j : ℕ) ≤ 2^22 * angle (un i1 (x 0)) (un i2 (x 1)) (un i3 (x 2)) ∧
      ∑ b ∈ range 27, wB x (jt j b) * (e24 (ble tY i1 i2 i3 j) b j : ℕ) ≤ 2^22 * (2 - hE (un i1 (x 0)) (un i2 (x 1)) (un i3 (x 2))) := by
  obtain ⟨c, hc⟩ := cell_get h1 h2 h3 he
  rw [cellOK, cu3_ln, cu3_ln] at hc
  have lt (N b k : ℕ) : e24 N b k < 2^24 := Nat.mod_lt _ (by norm_num)
  obtain ⟨a, b⟩ := cell1_sound (ch_lt i1 h1) (ch_lt i2 h2) (ch_lt i3 h3) (gat_gd 26 c.q) (gat_gd 26 c.g) (fun β _ => lt _ _ _) (fun β _ => lt _ _ _) hc hx
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨p, q⟩ := b j hj
  have e (X : List (List (List ℕ))) : ∑ b ∈ range 27, wB x (jt j b) * (e24 (ble X i1 i2 i3 ((27 * j + b) / 27)) ((27 * j + b) % 27) ((27 * j + b) / 27) : ℕ) = ∑ b ∈ range 27, wB x (jt j b) * (e24 (ble X i1 i2 i3 j) b j : ℕ) := by
    refine sum_congr rfl fun b hb => ?_
    have hb := mem_range.mp hb
    rw [show (27 * j + b) / 27 = j by omega, show (27 * j + b) % 27 = b by omega]
  rw [e] at p q
  exact ⟨p, q⟩
/-- **all cells** -/
theorem cells : Cells := by
  intro i hi he x hx
  have e1 : exm (i 1) (i 2) (i 0) = false := by rw [← exm_rot]; exact he
  have e2 : exm (i 2) (i 0) (i 1) = false := by rw [← exm_rot]; exact e1
  obtain ⟨g, b0⟩ := cell_blk (hi 0) (hi 1) (hi 2) he hx
  obtain ⟨-, b1⟩ := cell_blk (hi 1) (hi 2) (hi 0) e1 (x := ![x 1, x 2, x 0]) (by intro k; fin_cases k <;> exact hx _)
  obtain ⟨-, b2⟩ := cell_blk (hi 2) (hi 0) (hi 1) e2 (x := ![x 2, x 0, x 1]) (by intro k; fin_cases k <;> exact hx _)
  have w1 (b : ℕ) : wB ![x 1, x 2, x 0] (jt 1 b) = wB x (jt 0 b) := by
    simp only [wB, jt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]; ring
  have w2 (b : ℕ) : wB ![x 2, x 0, x 1] (jt 2 b) = wB x (jt 0 b) := by
    simp only [wB, jt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]; ring
  have p0 := b0 0 (by norm_num); have p1 := b1 1 (by norm_num); have p2 := b2 2 (by norm_num)
  simp only [w1, w2, ble, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at p0 p1 p2
  have s (h : ℝ) : (2:ℝ)^23 - 2^22 * h = 2^22 * (2 - h) := by ring
  exact ⟨by rw [gram_Dl]; exact g, p0.1, p1.1, p2.1, by rw [s, hE_eq]; exact p0.2, by rw [s, hE_eq]; exact p1.2, by rw [s, hE_eq]; exact p2.2⟩
end P24.PriceCalc
