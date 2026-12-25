import P24.IndSel

/-! # Adding the lanes of each graph -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk
open T24.Ind (NG)

theorem mask_all (w p e : ℕ) (hw : w * p = 20736) (he : e ≤ p) : NG * (2^(w*e) - 1) = L w (p*32) fun k => if k % p < e then 2^w - 1 else 0 := by
  have a : 2^(w*e) - 1 = L w p fun k => if k < e then 2^w - 1 else 0 := by
    rw [← L_ext he]
    clear hw he
    induction e with
    | zero => simp [L]
    | succ n ih =>
      have e : L w (n+1) (fun _ => 2^w - 1) = L w n (fun _ => 2^w - 1) + (2^w - 1) * 2^(w*n) := by unfold L; rw [sum_range_succ]
      have p1 := Nat.two_pow_pos w; have p2 := Nat.two_pow_pos (w*n)
      rw [e, ← ih, mul_add, mul_one, pow_add, Nat.sub_mul, one_mul, mul_comm (2^w)]
      have : 2^(w*n) ≤ 2^(w*n) * 2^w := Nat.le_mul_of_pos_right _ p1
      omega
  rw [NG_eq, L_mul, a, ← hw, ← L_reg]
  refine L_congr fun g _ => ?_
  rw [one_mul]; exact L_congr fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- the lanes `p g + q j`, `j < n`, of the graph `g` have the sum `T g` -/
def St (w p q n B : ℕ) (T : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, x = L w (p*32) f ∧ (∀ k < p*32, f k ≤ B) ∧ ∀ g < 32, ∑ j ∈ range n, f (p*g + q*j) = T g
theorem lane_lt {p g r : ℕ} (hg : g < 32) (hr : r < p) : p*g + r < p*32 := by
  calc _ < p*g + p := by omega
    _ = p*(g+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg
/-- moving down by `d` lanes, with zeros at the end -/
theorem shr_ext {w n B : ℕ} {f : ℕ → ℕ} (d : ℕ) (hd : d ≤ n) (hf : ∀ k < n, f k ≤ B) (hB : B < 2^w) :
    L w n f >>> (w*d) = L w n fun k => if k < n - d then f (k+d) else 0 := by
  rw [L_shr d hd fun k hk => (hf k hk).trans_lt hB, L_ext (Nat.sub_le n d)]

theorem step2 {w p q n d e B : ℕ} {T : ℕ → ℕ} {x : ℕ} (hw : w * p = 20736) (hd : d = q*n) (h1 : ∀ j < 2*n, q*j < p) (h2 : ∀ j < n, q*j < e) (he : e ≤ p) (hdp : d ≤ p)
    (hB : 2*B < 2^w) (h : St w p q (2*n) B T x) : St w p q n (2*B) T ((x + x >>> (w*d)) &&& (NG * (2^(w*e) - 1))) := by
  obtain ⟨f, rfl, hf, hT⟩ := h
  have d32 : d ≤ p*32 := by omega
  let s : ℕ → ℕ := fun k => f k + (if k < p*32 - d then f (k+d) else 0)
  have le (k) (hk : k < p*32) : s k ≤ 2*B := by
    have a := hf k hk
    have b : (if k < p*32 - d then f (k+d) else 0) ≤ B := by
      split_ifs with c
      · exact hf (k+d) (by omega)
      · omega
    show f k + _ ≤ _; omega
  refine ⟨fun k => if k % p < e then s k else 0, ?_, fun k hk => ?_, fun g hg => ?_⟩
  · rw [shr_ext d d32 hf (by omega), L_add, mask_all w p e hw he]
    rw [L_and (f := s) (fun k hk => (le k hk).trans_lt hB) (fun k _ => by split_ifs <;> have := Nat.two_pow_pos w <;> omega)]
    refine L_congr fun k hk => ?_
    by_cases c : k % p < e
    · rw [if_pos c, if_pos c, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((le k hk).trans_lt hB)]
    · rw [if_neg c, if_neg c]; exact Nat.and_zero _
  · show (if _ then _ else _) ≤ _
    split_ifs with c
    · exact le k hk
    · omega
  · rw [← hT g hg, two_mul, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have a := h1 (n+j) (by omega)
    have b := h2 j hj
    rw [mul_add, ← hd] at a
    have c := lane_lt hg a
    have b1 : p*g + q*j < p*32 - d := by omega
    show (if _ then f _ + _ else _) = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), if_pos b, if_pos b1, mul_add, ← hd, show p*g + q*j + d = p*g + (d + q*j) by ring]

theorem step3' {w p q n d e B : ℕ} {T : ℕ → ℕ} {x : ℕ} (hw : w * p = 20736) (hd : d = q*n) (h1 : ∀ j < 3*n, q*j < p) (h2 : ∀ j < n, q*j < e) (he : e ≤ p) (hdp : d ≤ p)
    (hB : 3*B < 2^w) (h : St w p q (3*n) B T x) : ∃ f : ℕ → ℕ, ((x + x >>> (w*d) + x >>> (w*(2*d))) &&& (NG * (2^(w*e) - 1))) = L w (p*32) f ∧ (∀ k < p*32, f k ≤ 3*B) ∧
      (∀ g < 32, ∑ j ∈ range n, f (p*g + q*j) = T g) ∧ ∀ k, e ≤ k % p → f k = 0 := by
  obtain ⟨f, rfl, hf, hT⟩ := h
  have d32 : 2*d ≤ p*32 := by omega
  let s : ℕ → ℕ := fun k => f k + (if k < p*32 - d then f (k+d) else 0) + (if k < p*32 - 2*d then f (k+2*d) else 0)
  have le (k) (hk : k < p*32) : s k ≤ 3*B := by
    have a := hf k hk
    have b : (if k < p*32 - d then f (k+d) else 0) ≤ B := by
      split_ifs with c
      · exact hf (k+d) (by omega)
      · omega
    have b' : (if k < p*32 - 2*d then f (k+2*d) else 0) ≤ B := by
      split_ifs with c
      · exact hf (k+2*d) (by omega)
      · omega
    show f k + _ + _ ≤ _; omega
  refine ⟨fun k => if k % p < e then s k else 0, ?_, fun k hk => ?_, fun g hg => ?_, fun k hk => if_neg (by omega)⟩
  · rw [shr_ext d (by omega) hf (by omega), shr_ext (2*d) d32 hf (by omega), L_add, L_add, mask_all w p e hw he]
    rw [L_and (f := s) (fun k hk => (le k hk).trans_lt hB) (fun k _ => by split_ifs <;> have := Nat.two_pow_pos w <;> omega)]
    refine L_congr fun k hk => ?_
    by_cases c : k % p < e
    · rw [if_pos c, if_pos c, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((le k hk).trans_lt hB)]
    · rw [if_neg c, if_neg c]; exact Nat.and_zero _
  · show (if _ then _ else _) ≤ _
    split_ifs with c
    · exact le k hk
    · omega
  · rw [← hT g hg, show 3*n = n + n + n by ring, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have a := h1 (2*n+j) (by omega)
    have b := h2 j hj
    rw [mul_add, show q*(2*n) = 2*d by rw [hd]; ring] at a
    have c := lane_lt hg a
    have b1 : p*g + q*j < p*32 - d := by omega
    have b2 : p*g + q*j < p*32 - 2*d := by omega
    show (if _ then f _ + _ + _ else _) = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), if_pos b, if_pos b1, if_pos b2, mul_add q n j, ← hd, mul_add q (n+n) j, show q*(n+n) = 2*d by rw [hd]; ring,
      show p*g + q*j + d = p*g + (d + q*j) by ring, show p*g + q*j + 2*d = p*g + (2*d + q*j) by ring]
theorem step3 {w p q n d e B : ℕ} {T : ℕ → ℕ} {x : ℕ} (hw : w * p = 20736) (hd : d = q*n) (h1 : ∀ j < 3*n, q*j < p) (h2 : ∀ j < n, q*j < e) (he : e ≤ p) (hdp : d ≤ p)
    (hB : 3*B < 2^w) (h : St w p q (3*n) B T x) : St w p q n (3*B) T ((x + x >>> (w*d) + x >>> (w*(2*d))) &&& (NG * (2^(w*e) - 1))) := by
  obtain ⟨f, a, b, c, -⟩ := step3' hw hd h1 h2 he hdp hB h; exact ⟨f, a, b, c⟩
theorem last3 {w p q B : ℕ} {T : ℕ → ℕ} {x : ℕ} (hw : w * p = 20736) (h1 : ∀ j < 3, q*j < p) (hB : 3*B < 2^w) (h : St w p q (3*1) B T x) :
    ((x + x >>> (w*q) + x >>> (w*(2*q))) &&& (NG * (2^(w*1) - 1))) = L 20736 32 T := by
  have p0 : 0 < p := by have := h1 0 (by norm_num); omega
  obtain ⟨f, a, b, c, z⟩ := step3' (n := 1) (e := 1) hw (mul_one q).symm h1 (fun j hj => by rw [Nat.lt_one_iff.mp hj]; norm_num) p0 (by have := h1 1 (by norm_num); omega) hB h
  rw [a, ← L_reg, hw]
  refine L_congr fun g hg => ?_
  have c := c g hg
  rw [sum_range_one, mul_zero, add_zero] at c
  obtain ⟨m, rfl⟩ : ∃ m, p = 1 + m := ⟨p - 1, by omega⟩
  rw [L_split, L_congr (n := m) (g := fun _ => 0) (fun k hk => z _ (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega)), ← c]
  simp [L]

attribute [local irreducible] T24.Ind.rep T24.Ind.NG
/-- one halving, one division by three -/
def F2 (n a e x : ℕ) : ℕ := (x + x >>> a) &&& (n * (2^e - 1))
def F3 (n a b e x : ℕ) : ℕ := (x + x >>> a + x >>> b) &&& (n * (2^e - 1))
theorem f288 (x : ℕ) : T24.Ind.fold288 x = F3 NG 72 144 72 (F2 NG 216 216 (F2 NG 432 432 (F3 NG 864 1728 864 (F2 NG 2592 2592 (F2 NG 5184 5184 (F2 NG 10368 10368 x)))))) := by
  unfold T24.Ind.fold288 F2 F3; simp only [oa, os, om, on, or', op]
theorem f24 (x : ℕ) : T24.Ind.fold24 x = F3 NG 900 1800 36 (F2 NG 2700 2700 (F2 NG 5400 5400 (F2 NG 10800 10800 x))) := by
  unfold T24.Ind.fold24 F2 F3; simp only [oa, os, om, on, or', op]

/-- the sum of the 288 slots of each graph -/
theorem fold288_eq {h : ℕ → ℕ} (hh : ∀ k < 9216, h k ≤ 5 * 2^60) : T24.Ind.fold288 (sl h) = L 20736 32 fun g => ∑ t ∈ range 288, h (288*g + t) := by
  refine (f288 _).trans ?_
  set T : ℕ → ℕ := fun g => ∑ t ∈ range 288, h (288*g + t) with hT
  have s0 : St 72 288 1 (2*144) (5 * 2^60) T (sl h) := ⟨h, rfl, hh, fun g _ => by simp only [one_mul]; rfl⟩
  have s1 := step2 (d := 144) (e := 144) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s0
  have s2 := step2 (n := 72) (d := 72) (e := 72) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s1
  have s3 := step2 (n := 36) (d := 36) (e := 36) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s2
  have s4 := step3 (n := 12) (d := 12) (e := 12) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s3
  have s5 := step2 (n := 6) (d := 6) (e := 6) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s4
  have s6 := step2 (n := 3) (d := 3) (e := 3) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s5
  exact last3 (by norm_num) (fun j hj => by omega) (by norm_num) s6
/-- the sum of the diagonal lanes of each graph -/
theorem fold24_eq {h : ℕ → ℕ} (hh : ∀ k < 18432, h k ≤ 6 * 352321536) : T24.Ind.fold24 (L 36 18432 h) = L 20736 32 fun g => ∑ t ∈ range 24, h (576*g + 25*t) := by
  refine (f24 _).trans ?_
  set T : ℕ → ℕ := fun g => ∑ t ∈ range 24, h (576*g + 25*t) with hT
  have s0 : St 36 576 25 (2*12) (6 * 352321536) T (L 36 18432 h) := ⟨h, rfl, hh, fun g _ => rfl⟩
  have s1 := step2 (d := 300) (e := 300) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s0
  have s2 := step2 (n := 6) (d := 150) (e := 150) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s1
  have s3 := step2 (n := 3) (d := 75) (e := 75) (by norm_num) (by norm_num) (fun j hj => by omega) (fun j hj => by omega) (by norm_num) (by norm_num) (by norm_num) s2
  exact last3 (by norm_num) (fun j hj => by omega) (by norm_num) s3
end P24.Ind
