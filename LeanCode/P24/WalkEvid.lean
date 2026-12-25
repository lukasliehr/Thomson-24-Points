import P24.WalkBeat
import P24.WalkReg
/-! # The evidence for a graph with 24 vertices -/
namespace P24.Walk
open Finset Hull24

/-! ### Reductions, patterns and keys -/
/-- `T` has a reduction with the pattern number `q` and the sums `s`, `t` of the ranks -/
def Red (T : AdjTable) (q s t : ℕ) : Prop :=
  (∃ y a b c d, hood T y = {a, b, c, d} ∧ dgr T y = 4 ∧ a ≠ b ∧ c ≠ d ∧ T a b = false ∧ T c d = false ∧
    q = 6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d) ∧ s = r1 T y ∧ t = r2 T y) ∨
  (∃ y z a c, T y z = true ∧ dgr T y = 5 ∧ dgr T z = 5 ∧ a ≠ c ∧ hood T y ∩ hood T z = {a, c} ∧
    q = 36 + T24.prd (dgr T a) (dgr T c) ∧ s = r1 T y + r1 T z ∧ t = r2 T y + r2 T z) ∨
  (∃ y z a c, T y z = true ∧ dgr T y = 7 ∧ dgr T z = 7 ∧ a ≠ c ∧ hood T y ∩ hood T z = {a, c} ∧ dgr T a ≤ 5 ∧ dgr T c ≤ 5 ∧
    q = 42 + ((if dgr T a = 4 then 1 else 0) + (if dgr T c = 4 then 1 else 0)) ∧ s = r1 T y + r1 T z ∧ t = r2 T y + r2 T z)
theorem listed_iff (T : AdjTable) : Listed T ↔ ∃ q s t, Red T q s t ∧ T24.has (pats T) q ≠ 0 := by
  constructor
  · rintro (⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, h8⟩)
    · exact ⟨_, _, _, .inl ⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, rfl, rfl, rfl⟩, h7⟩
    · exact ⟨_, _, _, .inr (.inl ⟨y, z, a, c, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩), h6⟩
    · exact ⟨_, _, _, .inr (.inr ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl⟩), h8⟩
  · rintro ⟨q, s, t, (⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, rfl, _, _⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, rfl, _, _⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, rfl, _, _⟩), h⟩
    · exact .inl ⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, h⟩
    · exact .inr (.inl ⟨y, z, a, c, h1, h2, h3, h4, h5, h⟩)
    · exact .inr (.inr ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, h⟩)
/-- the key as one number -/
def key (q s t : ℕ) : ℕ := ((47 - q) * 2^20 + s) * 2^24 + t

/-! ### Reading the programs -/
theorem sw_cases {k a0 a1 a2 a3 a4 a5 a6 a7 : ℕ} (h : T24.sw k a0 a1 a2 a3 a4 a5 a6 a7 ≠ 0) :
    a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a4 ≠ 0 ∨ a5 ≠ 0 ∨ a6 ≠ 0 ∨ a7 ≠ 0 := by
  rcases k with _|_|_|_|_|_|_|k
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
theorem lane3 {G : AdjTable} (v : Vertex) : (dw G >>> (v.val <<< 5)) &&& 3 = dgr G v &&& 3 := by
  rw [show 3 = 2^2 - 1 from rfl, dw, lane_lv (dgr_lt G) v (by norm_num), Nat.and_two_pow_sub_one_eq_mod]
theorem pr_word (G : AdjTable) (i j : Vertex) : T24.pr (dw G) i.val j.val = T24.prd (dgr G i) (dgr G j) := by
  change (T24.PT >>> (((((dw G >>> (i.val <<< 5)) &&& 3) <<< 2) + ((dw G >>> (j.val <<< 5)) &&& 3)) <<< 3)) &&& 255 = _
  rw [lane3, lane3]; rfl
theorem prd_comm (d e : ℕ) : T24.prd d e = T24.prd e d := by
  have : ∀ x < 4, ∀ y < 4, (T24.PT >>> (((x <<< 2) + y) <<< 3)) &&& 255 = (T24.PT >>> (((y <<< 2) + x) <<< 3)) &&& 255 := by decide +kernel
  have m (d : ℕ) : d &&& 3 < 4 := by rw [show 3 = 2^2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
  exact this _ (m d) _ (m e)
theorem bit_row (G : AdjTable) (i j : Vertex) : (T24.row (word G) i.val >>> j.val) &&& 1 = if G i j = true then 1 else 0 := by
  rw [row_word, bit_and_one]; simp
theorem bit_big {x j : ℕ} (hx : x < 2^24) (hj : 24 ≤ j) : (x >>> j) &&& 1 = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]; rfl
theorem row_lt (G : AdjTable) (v : ℕ) : T24.row (word G) v < 2^24 := by
  change _ &&& (2^24 - 1) < _; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
theorem row_bit_vertex {G : AdjTable} {i j : ℕ} (h : (T24.row (word G) i >>> j) &&& 1 ≠ 0) : ∃ i' j' : Vertex, i = i'.val ∧ j = j'.val ∧ G i' j' = true := by
  have hi : i < 24 := by by_contra k; rw [row_big G (not_lt.mp k), Nat.zero_shiftRight, Nat.zero_and] at h; exact h rfl
  have hj : j < 24 := by by_contra k; exact h (bit_big (row_lt G i) (not_lt.mp k))
  refine ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl, ?_⟩
  have := bit_row G ⟨i, hi⟩ ⟨j, hj⟩
  by_contra k; rw [if_neg k] at this; exact h this
theorem two_shl {a b : Vertex} (h : a ≠ b) : 1 <<< a.val + 1 <<< b.val = wd {a, b} := by
  rw [one_shl, one_shl, wd_add (by simpa using h)]; rfl
theorem pair_sdiff {x w : Vertex} (h : x ≠ w) : ({x, w} : Finset Vertex) \ {x} = {w} := by
  ext i; simp only [mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun k => k.1.resolve_left k.2, fun k => ⟨.inr k, fun e => h (e.symm.trans k)⟩⟩
theorem epat3_eq (D c a b t : ℕ) : T24.epat3 D c a b t = T24.ifz (Nat.xor c (1 <<< a + 1 <<< b)) (T24.ifz t (36 + T24.pr D a b) (T24.fpat (T24.dg D a) (T24.dg D b))) 99 := rfl
theorem fpat_eq (da db : ℕ) : T24.fpat da db = T24.ifz (((da - 5) + (db - 5)) + ((4 - da) + (4 - db))) ((42 + (5 - da)) + (5 - db)) 99 := rfl
theorem fpat_comm (da db : ℕ) : T24.fpat da db = T24.fpat db da := by
  rw [fpat_eq, fpat_eq, show ((da - 5) + (db - 5)) + ((4 - da) + (4 - db)) = ((db - 5) + (da - 5)) + ((4 - db) + (4 - da)) by omega,
    show (42 + (5 - da)) + (5 - db) = (42 + (5 - db)) + (5 - da) by omega]
theorem epat1_45 (D c : ℕ) : T24.epat1 D c 45 = T24.epat3 D c (T24.ix (T24.low c)) (T24.ix (T24.low (c - 1 <<< (T24.ix (T24.low c))))) 0 := by
  unfold T24.epat1; rw [show Nat.xor 45 45 = 0 from xor_zero_iff.mpr rfl, ifz_zero]; rfl
theorem epat1_63 (D c : ℕ) : T24.epat1 D c 63 = T24.epat3 D c (T24.ix (T24.low c)) (T24.ix (T24.low (c - 1 <<< (T24.ix (T24.low c))))) 1 := by
  unfold T24.epat1
  rw [ifz_pos (x := Nat.xor 63 45) (fun h => absurd (xor_zero_iff.mp h) (by norm_num)), xor_zero_iff.mpr rfl, ifz_zero]; rfl
/-- the two elements of a pair in the order of the program -/
theorem pair_low {a c : Vertex} (h : a ≠ c) : ∃ x y, x ≠ y ∧ ({x, y} : Finset Vertex) = {a, c} ∧ ((x = a ∧ y = c) ∨ (x = c ∧ y = a)) ∧
    T24.ix (T24.low (wd {a, c})) = x.val ∧ T24.ix (wd {a, c} - 1 <<< x.val) = y.val ∧ T24.low (wd {a, c}) = wd {x} := by
  obtain ⟨x, hx, h1, h2⟩ := ix_low (r := {a, c}) ⟨a, by simp⟩
  rcases (by simpa using hx : x = a ∨ x = c) with rfl | rfl
  · exact ⟨x, c, h, rfl, .inl ⟨rfl, rfl⟩, h1, ix_other h, h2⟩
  · refine ⟨x, a, h.symm, pair_comm _ _, .inr ⟨rfl, rfl⟩, h1, ?_, h2⟩
    rw [pair_comm]; exact ix_other h.symm

section
variable {T : AdjTable} (dg : ∀ i, dgr T i ≤ 7)
include dg
theorem epat_five {y z a c : Vertex} (e : T y z = true) (hy : dgr T y = 5) (hz : dgr T z = 5) (ac : a ≠ c) (com : hood T y ∩ hood T z = {a, c}) :
    T24.epat (word T) (dw T) y.val z.val = 36 + T24.prd (dgr T a) (dgr T c) := by
  obtain ⟨x, w, xw, xe, xo, h1, h2, h3⟩ := pair_low ac
  change T24.ifz ((T24.row (word T) y.val >>> z.val) &&& 1) 99 (T24.epat1 (dw T) (T24.row (word T) y.val &&& T24.row (word T) z.val) ((T24.dg (dw T) y.val <<< 3) + T24.dg (dw T) z.val)) = _
  rw [bit_row, if_pos e, ifz_pos one_ne_zero, dg_dw T dg, dg_dw T dg, hy, hz, row_word, row_word, wd_and, com]
  rw [show (5 <<< 3) + 5 = 45 from rfl, epat1_45]
  have h4 : T24.ix (T24.low (wd {a, c} - 1 <<< x.val)) = w.val := by
    rw [← xe, one_shl, wd_sub (by simp), pair_sdiff xw]
    obtain ⟨i, hi, k, _⟩ := ix_low (r := {w}) ⟨w, by simp⟩
    rw [k, mem_singleton.mp hi]
  rw [h1, h4]
  rw [epat3_eq, two_shl xw, xe, xor_zero_iff.mpr rfl, ifz_zero, ifz_zero, pr_word]
  rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [prd_comm]
theorem epat_seven {y z a c : Vertex} (e : T y z = true) (hy : dgr T y = 7) (hz : dgr T z = 7) (ac : a ≠ c) (com : hood T y ∩ hood T z = {a, c}) :
    T24.epat (word T) (dw T) y.val z.val = T24.fpat (dgr T a) (dgr T c) := by
  obtain ⟨x, w, xw, xe, xo, h1, h2, h3⟩ := pair_low ac
  change T24.ifz ((T24.row (word T) y.val >>> z.val) &&& 1) 99 (T24.epat1 (dw T) (T24.row (word T) y.val &&& T24.row (word T) z.val) ((T24.dg (dw T) y.val <<< 3) + T24.dg (dw T) z.val)) = _
  rw [bit_row, if_pos e, ifz_pos one_ne_zero, dg_dw T dg, dg_dw T dg, hy, hz, row_word, row_word, wd_and, com]
  rw [show (7 <<< 3) + 7 = 63 from rfl, epat1_63]
  have h4 : T24.ix (T24.low (wd {a, c} - 1 <<< x.val)) = w.val := by
    rw [← xe, one_shl, wd_sub (by simp), pair_sdiff xw]
    obtain ⟨i, hi, k, _⟩ := ix_low (r := {w}) ⟨w, by simp⟩
    rw [k, mem_singleton.mp hi]
  rw [h1, h4]
  rw [epat3_eq, two_shl xw, xe, xor_zero_iff.mpr rfl, ifz_zero, ifz_pos one_ne_zero, dg_dw T dg, dg_dw T dg]
  rcases xo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact fpat_comm _ _
end
theorem has_lt {m q : ℕ} (hm : m < 2^48) (h : T24.has m q ≠ 0) : q < 48 := by
  by_contra k
  apply h
  change (m >>> q) &&& 1 = 0
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp k)))]; rfl
end P24.Walk
