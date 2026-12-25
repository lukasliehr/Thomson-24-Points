import P24.WalkBits
import T24.Walk
/-! # The exact meaning of the packed programs, I: vertex sets, graph words, lanes -/
namespace P24.Walk
open Finset Hull24

/-! ### Number words for vertex sets, sets of pairs and lane functions -/
abbrev VV := Vertex × Vertex
def eV (i : Vertex) : ℕ := i.val
def e32 (i : Vertex) : ℕ := 32 * i.val
def eM (p : VV) : ℕ := 32 * p.1.val + p.2.val
def eL (p : VV) : ℕ := 24 * p.1.val + p.2.val
theorem inj_V : Function.Injective eV := fun _ _ h => Fin.ext h
theorem inj_32 : Function.Injective e32 := fun a b h => Fin.ext (by unfold e32 at h; omega)
theorem inj_M : Function.Injective eM := fun a b h => by
  unfold eM at h; have := a.2.isLt; have := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem inj_L : Function.Injective eL := fun a b h => by
  unfold eL at h; have := a.2.isLt; have := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
/-- a set of vertices as a 24-bit number -/
def wd (r : Finset Vertex) : ℕ := bw eV r
/-- a set of vertices, one lane of 32 bits for each -/
def ls (r : Finset Vertex) : ℕ := bw e32 r
/-- a set of pairs, bit `32 i + j` -/
def mb (R : Finset VV) : ℕ := bw eM R
/-- a function on the vertices in lanes of 32 bits -/
def lv (f : Vertex → ℕ) : ℕ := pl 32 eV f
/-- a matrix in lanes of 32 bits -/
def mv (f : VV → ℕ) : ℕ := pl 32 eL f
/-- the pairs of adjacent vertices -/
def dart (G : AdjTable) : Finset VV := univ.filter fun p => G p.1 p.2 = true
@[simp] theorem mem_dart {G : AdjTable} {p : VV} : p ∈ dart G ↔ G p.1 p.2 = true := by simp [dart]
def word (G : AdjTable) : ℕ := mb (dart G)

theorem ls_eq (r : Finset Vertex) : ls r = lv fun i => if i ∈ r then 1 else 0 := by
  classical
  have := bw_eq_pl (w := 32) eV r 0
  rw [pow_zero] at this
  exact this
theorem wd_lt (r : Finset Vertex) : wd r < 2^24 :=
  (sum_le_sum_of_subset (subset_univ r)).trans_lt (show bw eV univ < 2^24 by decide +kernel)
theorem wd_univ : wd univ = 16777215 := by decide +kernel
theorem wd_bit (r : Finset Vertex) (i : Vertex) : (wd r).testBit i.val = true ↔ i ∈ r := testBit_bw_at inj_V r i
theorem wd_zero {r : Finset Vertex} : wd r = 0 ↔ r = ∅ := by
  rw [show (0:ℕ) = wd ∅ from rfl]; exact bw_inj inj_V
theorem wd_inj {r s : Finset Vertex} : wd r = wd s ↔ r = s := bw_inj inj_V
theorem wd_and (r s : Finset Vertex) : wd r &&& wd s = wd (r ∩ s) := bw_and inj_V r s
theorem wd_or (r s : Finset Vertex) : wd r ||| wd s = wd (r ∪ s) := bw_or inj_V r s
theorem wd_add {r s : Finset Vertex} (h : Disjoint r s) : wd r + wd s = wd (r ∪ s) := bw_add eV h
theorem wd_sub {r s : Finset Vertex} (h : s ⊆ r) : wd r - wd s = wd (r \ s) := bw_sub eV h
theorem wd_single (i : Vertex) : wd {i} = 2^i.val := bw_single eV i
/-- every number below `2^24` is a set of vertices -/
theorem exists_wd {x : ℕ} (h : x < 2^24) : ∃ r, x = wd r := by
  refine ⟨univ.filter fun i : Vertex => x.testBit i.val = true, ?_⟩
  have := and_bw inj_V x univ
  rw [show bw eV univ = 2^24 - 1 from wd_univ, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h] at this
  exact this
theorem mask24 (x : ℕ) : ∃ r, x &&& 16777215 = wd r := exists_wd (by rw [show 16777215 = 2^24-1 by rfl]; exact Nat.and_lt_two_pow _ (by decide))

theorem ls_and (r s : Finset Vertex) : ls r &&& ls s = ls (r ∩ s) := bw_and inj_32 r s
theorem ls_or (r s : Finset Vertex) : ls r ||| ls s = ls (r ∪ s) := bw_or inj_32 r s
theorem ls_sub {r s : Finset Vertex} (h : s ⊆ r) : ls r - ls s = ls (r \ s) := bw_sub e32 h
theorem ls_zero {r : Finset Vertex} : ls r = 0 ↔ r = ∅ := by
  rw [show (0:ℕ) = ls ∅ from rfl]; exact bw_inj inj_32
theorem mb_and (r s : Finset VV) : mb r &&& mb s = mb (r ∩ s) := bw_and inj_M r s
theorem mb_or (r s : Finset VV) : mb r ||| mb s = mb (r ∪ s) := bw_or inj_M r s
theorem mb_add {r s : Finset VV} (h : Disjoint r s) : mb r + mb s = mb (r ∪ s) := bw_add eM h
theorem mb_sub {r s : Finset VV} (h : s ⊆ r) : mb r - mb s = mb (r \ s) := bw_sub eM h
theorem mb_zero {r : Finset VV} : mb r = 0 ↔ r = ∅ := by
  rw [show (0:ℕ) = mb ∅ from rfl]; exact bw_inj inj_M
theorem mb_bit (R : Finset VV) (t : ℕ) : (mb R).testBit t = true ↔ ∃ p ∈ R, 32 * p.1.val + p.2.val = t := testBit_bw inj_M R t
theorem mb_bit_at (R : Finset VV) (p : VV) : (mb R).testBit (32 * p.1.val + p.2.val) = true ↔ p ∈ R := testBit_bw_at inj_M R p
theorem mb_lt (R : Finset VV) : mb R < 2^768 :=
  (sum_le_sum_of_subset (subset_univ R)).trans_lt (show bw eM univ < 2^768 by decide +kernel)
theorem word_bit (G : AdjTable) (i j : Vertex) : (word G).testBit (32 * i.val + j.val) = G i j := by
  apply Bool.eq_iff_iff.mpr; rw [word, mb_bit_at _ (i, j), mem_dart]

/-! ### The constants -/
theorem L32_eq : T24.L32 = bw e32 univ := by decide +kernel
theorem K31_eq : T24.K31 = bw (fun k : Vertex => 31 * k.val) univ := by decide +kernel
theorem KC_eq : T24.KC = bw (fun k : Vertex => 744 - 31 * k.val) univ := by decide +kernel
theorem LT_eq : T24.LT = mb (univ.filter fun p => p.2 < p.1) := by decide +kernel
theorem L768_eq : T24.L768 = bw (fun k : Vertex => 768 * k.val) univ := by decide +kernel
theorem K767_eq : T24.K767 = bw (fun k : Vertex => 767 * k.val) univ := by decide +kernel
theorem K736_eq : T24.K736 = bw (fun k : Vertex => 736 * k.val) univ := by decide +kernel
theorem LL_eq : T24.LL = bw (fun p : VV => 32 * eL p) univ := by decide +kernel
theorem LN_eq : T24.LN = bw (fun p : VV => 32 * eL p) (univ.filter fun p => p.1 ≠ p.2) := by decide +kernel
theorem RA_eq : T24.RA = bw (fun p : VV => 768 * p.1.val + p.2.val) univ := by decide +kernel

/-! ### Rows and sets of lanes -/
theorem shl5 (v : ℕ) : v <<< 5 = 32 * v := by rw [Nat.shiftLeft_eq]; omega
theorem row_mb (R : Finset VV) (v : Vertex) : T24.row (mb R) v.val = wd (univ.filter fun j => (v, j) ∈ R) := by
  change (mb R >>> (v.val <<< 5)) &&& 16777215 = _
  rw [← wd_univ, wd, and_bw inj_V, wd, shl5]
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and, Nat.testBit_shiftRight]
  exact mb_bit_at R (v, j)
theorem row_word (G : AdjTable) (v : Vertex) : T24.row (word G) v.val = wd (hood G v) := by
  rw [word, row_mb]; congr 1; ext j; simp
theorem row_big (G : AdjTable) {v : ℕ} (h : 24 ≤ v) : T24.row (word G) v = 0 := by
  change (word G >>> (v <<< 5)) &&& 16777215 = _
  have : word G >>> (v <<< 5) = 0 := by
    rw [shl5, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((mb_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [this, Nat.zero_and]
theorem spr_wd (r : Finset Vertex) : T24.spr (wd r) = ls r := by
  change (wd r * T24.K31) &&& T24.L32 = _
  have inj : Function.Injective fun p : VV => eV p.1 + 31 * p.2.val := fun a b h => by
    have := a.1.isLt; have := b.1.isLt; simp only [eV] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [K31_eq, L32_eq, wd, bw_mul, and_bw inj_32, ls]
  congr 1; ext i
  rw [mem_filter, testBit_bw inj]
  simp only [mem_univ, true_and, mem_product, and_true, eV, e32, Prod.exists]
  constructor
  · rintro ⟨a, k, h, e⟩
    have : a = i := Fin.ext (by omega)
    exact this ▸ h
  · exact fun h => ⟨i, i, h, by omega⟩
theorem msk_ls (r : Finset Vertex) : T24.msk (ls r) = wd r := by
  change ((ls r * T24.KC) >>> 744) &&& 16777215 = _
  have inj : Function.Injective fun p : VV => e32 p.1 + (744 - 31 * p.2.val) := fun a b h => by
    have := a.1.isLt; have := b.1.isLt; have := a.2.isLt; have := b.2.isLt; simp only [e32] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [KC_eq, ls, bw_mul, ← wd_univ, wd, and_bw inj_V, wd]
  congr 1; ext i
  rw [mem_filter, Nat.testBit_shiftRight, testBit_bw inj]
  simp only [mem_univ, true_and, mem_product, and_true, eV, e32, Prod.exists]
  constructor
  · rintro ⟨a, k, h, e⟩
    have := a.isLt; have := k.isLt; have := i.isLt
    have : a = i := Fin.ext (by omega)
    exact this ▸ h
  · exact fun h => ⟨i, i, h, by have := i.isLt; omega⟩
theorem cnt_ls (r : Finset Vertex) : T24.cnt (ls r) = r.card := by
  change ls r % (2^32 - 1) = _
  rw [ls_eq, lv, pl_mod] <;> simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  exact (card_le_univ r).trans_lt (by decide)

/-! ### Single vertices -/
theorem one_shl (i : Vertex) : 1 <<< i.val = wd {i} := by rw [wd_single, Nat.shiftLeft_eq, one_mul]
theorem bit_and_one (r : Finset Vertex) (i : Vertex) : (wd r >>> i.val) &&& 1 = if i ∈ r then 1 else 0 := by
  have h := Nat.testBit_shiftRight (i := i.val) (j := 0) (wd r)
  rw [Nat.add_zero] at h
  rw [show (1:ℕ) = 2^1-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have e : (wd r >>> i.val) % 2 = ((wd r >>> i.val).testBit 0).toNat := by
    rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one (wd r >>> i.val) with e|e <;> rw [e] <;> rfl
  rw [pow_one, e, h]
  split
  · rw [(wd_bit r i).mpr ‹_›]; rfl
  · rw [Bool.eq_false_iff.mpr (mt (wd_bit r i).mp ‹_›)]; rfl
theorem B768_eq : T24.B768 = 2^768 := by decide +kernel
theorem ix_pow (i : ℕ) (h : i < 32) : T24.ix (2^i) = i := by
  have : ∀ i < 32, T24.ix (2^i) = i := by decide +kernel
  exact this i h
theorem ixE_pow (i : ℕ) (h : i < 768) : T24.ixE (2^i) = i := by
  have : ∀ i < 768, T24.ixE (2^i) = i := by decide +kernel
  exact this i h
theorem two_mul_and (y z : ℕ) : 2^1 * y &&& 2^1 * z = 2^1 * (y &&& z) := by
  apply nat_ext; intro t
  rw [and_bit, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  simp only [Bool.and_eq_true, Nat.testBit_and]; tauto
theorem testBit_sub_pow {x m s : ℕ} (lt : x < 2^m) (h : x.testBit s = true) (t : ℕ) :
    (x - 2^s).testBit t = true ↔ x.testBit t = true ∧ t ≠ s := by
  have hs : s < m := by
    by_contra n
    rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at h
    exact Bool.false_ne_true h
  have e := bits_sum lt
  set B := (range m).filter (fun r => x.testBit r = true) with hB
  have sB : s ∈ B := mem_filter.mpr ⟨mem_range.mpr hs, h⟩
  have : x - 2^s = ∑ r ∈ B.erase s, 2^r := by
    have := add_sum_erase B (fun r => 2^r) sB
    rw [e]; omega
  rw [this, testBit_sum]
  have k : x.testBit t = true ↔ t ∈ B := by
    conv_lhs => rw [e]
    rw [testBit_sum]; simp
  rw [k]; simp [and_comm]
/-- `x &&& (2^m - x)` is a power of two that occurs in `x` -/
theorem low_gen {x m : ℕ} (h0 : x ≠ 0) (h : x < 2^m) : ∃ t, t < m ∧ x.testBit t = true ∧ x &&& (2^m - x) = 2^t := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    rcases Nat.even_or_odd x with ⟨y, hy⟩|⟨y, hy⟩
    · have : y < 2^m := by rw [pow_succ] at h; omega
      obtain ⟨t, h1, h2, h3⟩ := ih (x := y) (by omega) this
      have e : x = 2^1 * y := by omega
      have e' : 2^(m+1) - x = 2^1 * (2^m - y) := by rw [pow_succ]; omega
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · rw [e, Nat.testBit_two_pow_mul]; simp [h2]
      · rw [e', e, two_mul_and, h3, pow_succ]; ring
    · refine ⟨0, by omega, ?_, ?_⟩
      · rw [Nat.testBit_zero]; simp; omega
      · apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_and]
        have e : 2^(m+1) - x = 2^(m+1) - ((2*y) + 1) := by rw [hy]
        rw [e, Nat.testBit_two_pow_sub_succ (by omega)]
        cases t with
        | zero => simp [hy]
        | succ t =>
          have a : x.testBit (t+1) = y.testBit t := by rw [Nat.testBit_succ, hy]; congr 1; omega
          have b : (2*y).testBit (t+1) = y.testBit t := by rw [Nat.testBit_succ]; congr 1; omega
          rw [a, b]; cases y.testBit t <;> simp [Nat.testBit_succ]
theorem low_wd {r : Finset Vertex} (h : r.Nonempty) : ∃ i ∈ r, T24.low (wd r) = 2^i.val := by
  obtain ⟨t, h1, h2, h3⟩ := low_gen (x := wd r) (m := 24) (fun e => h.ne_empty (wd_zero.mp e)) (wd_lt r)
  exact ⟨⟨t, h1⟩, (wd_bit r ⟨t, h1⟩).mp h2, h3⟩
theorem ix_low {r : Finset Vertex} (h : r.Nonempty) : ∃ i ∈ r, T24.ix (T24.low (wd r)) = i.val ∧ T24.low (wd r) = wd {i} := by
  obtain ⟨i, hi, e⟩ := low_wd h
  exact ⟨i, hi, by rw [e, ix_pow _ (by omega)], by rw [e, wd_single]⟩
theorem ix_single (i : Vertex) : T24.ix (wd {i}) = i.val := by rw [wd_single, ix_pow _ (by omega)]
/-- the other element of a pair -/
theorem ix_other {a b : Vertex} (h : a ≠ b) : T24.ix (wd {a, b} - 1 <<< a.val) = b.val := by
  rw [one_shl, wd_sub (by simp), show ({a, b} \ {a} : Finset Vertex) = {b} by ext; simp; grind, ix_single]

/-! ### Loops over bits -/
theorem ifz_zero {α : Type} (a b : α) : T24.ifz 0 a b = a := rfl
theorem ifz_pos {α : Type} {x : ℕ} (h : x ≠ 0) (a b : α) : T24.ifz x a b = b := by
  cases x with
  | zero => exact absurd rfl h
  | succ => rfl
theorem ifz_ite {α : Type} (x : ℕ) (a b : α) : T24.ifz x a b = if x = 0 then a else b := by
  split
  · rename_i h; subst h; rfl
  · rw [ifz_pos ‹_›]

/-- the loop with fuel `n` -/
def runN (f : ℕ → ℕ → ℕ) (n E H : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun E H => T24.ifz E H 0)
   (fun _ ih E H => Nat.rec (motive := fun _ => ℕ) 0 (fun h _ => T24.ifz E (Nat.succ h) ((fun b => ih (Nat.sub E b) (f (T24.ixE b) (Nat.succ h))) (T24.lowE E))) H) n E H
theorem run_eq (f : ℕ → ℕ → ℕ) (E H : ℕ) : T24.run f E H = runN f 70 E H := rfl
theorem runN_sound (f : ℕ → ℕ → ℕ) (n : ℕ) : ∀ E H, E < 2^768 → runN f n E H ≠ 0 →
    H ≠ 0 ∧ ∀ t, E.testBit t = true → ∃ H', f t H' ≠ 0 := by
  induction n with
  | zero =>
    intro E H _ h
    change T24.ifz E H 0 ≠ 0 at h
    rw [ifz_ite] at h
    split at h
    · rename_i e; subst e; exact ⟨h, fun t ht => by simp at ht⟩
    · exact absurd rfl h
  | succ n ih =>
    intro E H lt h
    cases H with
    | zero => exact absurd rfl h
    | succ H =>
      refine ⟨Nat.succ_ne_zero _, ?_⟩
      change T24.ifz E (Nat.succ H) (runN f n (E - T24.lowE E) (f (T24.ixE (T24.lowE E)) (Nat.succ H))) ≠ 0 at h
      by_cases e : E = 0
      · subst e; exact fun t ht => by simp at ht
      rw [ifz_pos e] at h
      obtain ⟨s, h1, h2, h3⟩ := low_gen e lt
      have h3 : T24.lowE E = 2^s := by
        change E &&& (T24.B768 - E) = _
        rw [B768_eq]; exact h3
      rw [h3, ixE_pow _ h1] at h
      have le := Nat.ge_two_pow_of_testBit h2
      obtain ⟨a, b⟩ := ih _ _ (by omega) h
      intro t ht
      by_cases ts : t = s
      · subst ts; exact ⟨_, a⟩
      refine b t ?_
      exact (testBit_sub_pow lt h2 t).mpr ⟨ht, ts⟩
theorem run_sound {f : ℕ → ℕ → ℕ} {E H : ℕ} (lt : E < 2^768) (h : T24.run f E H ≠ 0) :
    H ≠ 0 ∧ ∀ t, E.testBit t = true → ∃ H', f t H' ≠ 0 := runN_sound f 70 E H lt h
end P24.Walk
