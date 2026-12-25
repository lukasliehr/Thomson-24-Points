import P24.WalkSpec
/-! # The exact meaning of the packed programs, II: degrees, ranks, neighbour matrix -/
namespace P24.Walk
open Finset Hull24

/-! ### Lane functions -/
theorem lv_and {f g : Vertex → ℕ} (hf : ∀ a, f a < 2^32) (hg : ∀ a, g a < 2^32) : lv f &&& lv g = lv fun a => f a &&& g a := pl_and inj_V hf hg
theorem lv_add (f g : Vertex → ℕ) : lv f + lv g = lv fun a => f a + g a := pl_add 32 eV f g
theorem lv_mul (f : Vertex → ℕ) (c : ℕ) : lv f * c = lv fun a => f a * c := pl_mul 32 eV f c
theorem lv_shl (f : Vertex → ℕ) (c : ℕ) : lv f <<< c = lv fun a => f a <<< c := pl_shl 32 eV f c
theorem lv_shr_and {f g : Vertex → ℕ} (c : ℕ) (hc : c ≤ 32) (hf : ∀ a, f a < 2^32) (hg : ∀ a, g a < 2^(32-c)) :
    (lv f >>> c) &&& lv g = lv fun a => (f a >>> c) &&& g a := pl_shr_and inj_V c hc hf hg
theorem lv_mod (f : Vertex → ℕ) (h : ∑ a, f a < 4294967295) : lv f % 4294967295 = ∑ a, f a := pl_mod 32 eV f h
theorem L32_ls : T24.L32 = ls univ := L32_eq
theorem L32_lv : T24.L32 = lv fun _ => 1 := by rw [L32_ls, ls_eq]; simp
theorem lv_const (c : ℕ) : T24.L32 * c = lv fun _ => c := by rw [L32_lv, lv_mul]; simp
theorem ls_mul (r : Finset Vertex) (c : ℕ) : ls r * c = lv fun i => if i ∈ r then c else 0 := by
  rw [ls_eq, lv_mul]; congr 1; funext i; split <;> simp
theorem L7_eq : T24.L7 = lv fun _ => 7 := by rw [← lv_const]; decide +kernel
theorem L273_eq : T24.L273 = lv fun _ => 273 := by rw [← lv_const]; decide +kernel
theorem lv_congr {f g : Vertex → ℕ} (h : ∀ i, f i = g i) : lv f = lv g := congrArg lv (funext h)

/-! ### Counting bits -/
/-- numbers in `N` lanes of width `w` -/
def sp (w N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ k ∈ range N, f k * 2^(w * k)
theorem sp_pl (w N : ℕ) (f : ℕ → ℕ) : sp w N f = pl w (Fin.val : Fin N → ℕ) (fun k => f k) :=
  (Fin.sum_univ_eq_sum_range (fun k => f k * 2^(w*k)) N).symm
theorem sp_congr {w N : ℕ} {f g : ℕ → ℕ} (h : ∀ k < N, f k = g k) : sp w N f = sp w N g :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]
theorem sp_and {w N : ℕ} {f g : ℕ → ℕ} (hf : ∀ k < N, f k < 2^w) (hg : ∀ k < N, g k < 2^w) :
    sp w N f &&& sp w N g = sp w N fun k => f k &&& g k := by
  simp only [sp_pl]; exact pl_and Fin.val_injective (fun a => hf a a.2) (fun a => hg a a.2)
theorem sp_shr_and {w N : ℕ} {f g : ℕ → ℕ} (c : ℕ) (hc : c ≤ w) (hf : ∀ k < N, f k < 2^w) (hg : ∀ k < N, g k < 2^(w-c)) :
    (sp w N f >>> c) &&& sp w N g = sp w N fun k => (f k >>> c) &&& g k := by
  simp only [sp_pl]; exact pl_shr_and Fin.val_injective c hc (fun a => hf a a.2) (fun a => hg a a.2)
theorem sp_add (w N : ℕ) (f g : ℕ → ℕ) : sp w N f + sp w N g = sp w N fun k => f k + g k := by
  simp only [sp, add_mul, sum_add_distrib]
theorem sp_sub {w N : ℕ} {f g : ℕ → ℕ} (h : ∀ k < N, g k ≤ f k) : sp w N f - sp w N g = sp w N fun k => f k - g k := by
  simp only [sp_pl]; exact pl_sub w _ (fun a => h a a.2)
/-- two lanes together -/
theorem sp_pair (w N : ℕ) (f : ℕ → ℕ) : sp w (2*N) f = sp (2*w) N fun k => f (2*k) + f (2*k+1) * 2^w := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have e1 : w*(2*N) = 2*w*N := by ring
    have e2 : w*(2*N+1) = w + 2*w*N := by ring
    unfold sp at ih ⊢
    rw [show 2*(N+1) = 2*N+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, e1, e2, pow_add]
    simp only []
    ring
theorem sp_shift {w N : ℕ} {f : ℕ → ℕ} (h : ∀ k < N, f k < 2^w) (z : f N = 0) :
    sp w N f >>> w = sp w N fun k => f (k+1) := by
  cases N with
  | zero => simp [sp]
  | succ N =>
    have e : sp w (N+1) f = f 0 + 2^w * sp w N fun k => f (k+1) := by
      unfold sp
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun k _ => by rw [show w*(k+1) = w + w*k by ring, pow_add]; ring
    rw [e, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    unfold sp
    rw [sum_range_succ]; simp only [z]; simp
theorem sp_cut (w N : ℕ) (f : ℕ → ℕ) : sp w (N+1) (fun i => if i < N then f i else 0) = sp w N f := by
  unfold sp; rw [sum_range_succ]
  simp only [lt_irrefl, if_false, zero_mul, add_zero]
  exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
theorem sp_up (w N : ℕ) (f : ℕ → ℕ) : sp w (N+1) (fun i => if i = 0 then 0 else f (i-1)) = sp w N fun k => f k * 2^w := by
  unfold sp; rw [sum_range_succ']
  simp only [if_true, zero_mul, add_zero]
  exact sum_congr rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel, show w*(k+1) = w + w*k by ring, pow_add]; ring
theorem and_low (u v w : ℕ) (h : u < 2^w) : (u + v * 2^w) &&& (2^w - 1) = u := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
theorem shr_low (u v w : ℕ) (h : u < 2^w) : (u + v * 2^w) >>> w = v := by
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h, Nat.zero_add]
theorem P1_eq : T24.P1 = sp 2 384 fun _ => 1 := by decide +kernel
theorem P2_eq : T24.P2 = sp 4 192 fun _ => 3 := by decide +kernel
theorem P4_eq : T24.P4 = sp 8 96 fun _ => 15 := by decide +kernel

theorem pop1 {b : ℕ → ℕ} (h : ∀ k, b k ≤ 1) :
    sp 1 768 b - ((sp 1 768 b >>> 1) &&& T24.P1) = sp 2 384 fun k => b (2*k) + b (2*k+1) := by
  rw [P1_eq, show 768 = 2*384 by rfl, sp_pair, sp_shr_and 1 (by decide)]
  · rw [sp_sub]
    · refine sp_congr fun k _ => ?_
      have := h (2*k); have := h (2*k+1)
      rw [shr_low _ _ 1 (by omega), Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro k _
      have := h (2*k); have := h (2*k+1)
      rw [shr_low _ _ 1 (by omega), Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  · intro k _; have := h (2*k); have := h (2*k+1); omega
  · intro k _; decide
theorem pop2 {b : ℕ → ℕ} (h : ∀ k, b k ≤ 2) : T24.degs1 (sp 2 384 b) = sp 4 192 fun k => b (2*k) + b (2*k+1) := by
  change (sp 2 384 b &&& T24.P2) + ((sp 2 384 b >>> 2) &&& T24.P2) = _
  rw [P2_eq, show 384 = 2*192 by rfl, sp_pair, sp_shr_and 2 (by decide), sp_and, sp_add]
  · refine sp_congr fun k _ => ?_
    have := h (2*k); have := h (2*k+1)
    rw [shr_low _ _ 2 (by omega), show (3:ℕ) = 2^2-1 by rfl, and_low _ _ 2 (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · intro k _; have := h (2*k); have := h (2*k+1); omega
  · intro k _; decide
  · intro k _; have := h (2*k); have := h (2*k+1); omega
  · intro k _; decide
theorem pop3 {b : ℕ → ℕ} (h : ∀ k, b k ≤ 4) (z : b 192 = 0) : T24.degs2 (sp 4 192 b) = sp 8 96 fun k => b (2*k) + b (2*k+1) := by
  change (sp 4 192 b + (sp 4 192 b >>> 4)) &&& T24.P4 = _
  rw [sp_shift (fun k _ => by have := h k; omega) z, sp_add, P4_eq, show 192 = 2*96 by rfl, sp_pair, sp_and]
  · refine sp_congr fun k _ => ?_
    have := h (2*k); have := h (2*k+1)
    exact and_low _ _ 4 (by omega)
  · intro k _; have := h (2*k); have := h (2*k+1); have := h (2*k+1+1); omega
  · intro k _; decide
theorem pop4 {b : ℕ → ℕ} (h : ∀ k, b k ≤ 8) (z : ∀ k, b (4*k+3) = 0) :
    ((sp 8 96 b * 65793) >>> 16) &&& (T24.L32 * 255) = lv fun i => b (4*i.val) + b (4*i.val+1) + b (4*i.val+2) := by
  let y : ℕ → ℕ := fun i => (if i < 24 then b (4*i) + (b (4*i) + b (4*i+1)) * 2^8 + (b (4*i) + b (4*i+1) + b (4*i+2)) * 2^16 + (b (4*i+1) + b (4*i+2)) * 2^24 else 0)
    + if i = 0 then 0 else b (4*(i-1)+2)
  have e : sp 8 96 b * 65793 = sp 32 25 y := by
    rw [show 96 = 2*(2*24) by rfl, sp_pair, sp_pair]
    have : sp 32 25 y = (sp 32 24 fun i => b (4*i) + (b (4*i) + b (4*i+1)) * 2^8 + (b (4*i) + b (4*i+1) + b (4*i+2)) * 2^16 + (b (4*i+1) + b (4*i+2)) * 2^24)
        + sp 32 24 fun i => b (4*i+2) * 2^32 := by
      rw [← sp_cut 32 24, ← sp_up 32 24 (fun i => b (4*i+2)), sp_add]
    rw [this, sp_add]
    unfold sp
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have := z k
    simp only []
    rw [show 2*(2*k) = 4*k by ring, show 2*(2*k+1) = 4*k+2 by ring, show 4*k+2+1 = 4*k+3 by ring, this]
    ring
  have m : T24.L32 * 255 = sp 32 25 fun i => if i < 24 then 255 else 0 := by decide +kernel
  have r : (lv fun i => b (4*i.val) + b (4*i.val+1) + b (4*i.val+2)) = sp 32 25 fun i => if i < 24 then b (4*i) + b (4*i+1) + b (4*i+2) else 0 := by
    rw [sp_cut 32 24 (fun i => b (4*i) + b (4*i+1) + b (4*i+2)), sp_pl]; rfl
  rw [e, m, r, sp_shr_and 16 (by decide)]
  · refine sp_congr fun k _ => ?_
    by_cases hk : k < 24
    · simp only [hk, if_true, y]
      have h0 := h (4*k); have h1 := h (4*k+1); have h2 := h (4*k+2)
      have h3 : (if k = 0 then 0 else b (4*(k-1)+2)) ≤ 8 := by split; omega; exact h _
      generalize (if k = 0 then 0 else b (4*(k-1)+2)) = t at h3
      rw [show (255:ℕ) = 2^8-1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      simp only [Nat.reducePow]
      generalize b (4*k) = g at *; generalize b (4*k+1) = i at *; generalize b (4*k+2) = j at *
      have e : g + (g + i) * 256 + (g + i + j) * 65536 + (i + j) * 16777216 + t = (t + 257*g + 256*i) + 65536*((g+i+j) + 256*(i+j)) := by ring
      rw [e, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega)]; omega
    · simp only [hk, if_false, Nat.and_zero]
  · intro k _
    simp only [y]
    have h0 := h (4*k); have h1 := h (4*k+1); have h2 := h (4*k+2)
    have h3 : (if k = 0 then 0 else b (4*(k-1)+2)) ≤ 8 := by split; omega; exact h _
    generalize (if k = 0 then 0 else b (4*(k-1)+2)) = t at h3
    split <;> omega
  · intro k _; split <;> decide

/-- `degs` counts the bits of the rows -/
theorem degs_mb (R : Finset VV) : T24.degs (mb R) = lv fun i => (univ.filter fun j => (i, j) ∈ R).card := by
  change ((T24.degs2 (T24.degs1 (mb R - ((mb R >>> 1) &&& T24.P1))) * 65793) >>> 16) &&& (T24.L32 * 255) = _
  let b : ℕ → ℕ := fun k => ((mb R).testBit k).toNat
  have b1 (k) : b k ≤ 1 := by simp only [b]; cases (mb R).testBit k <;> decide
  have b0 (k) (h : 768 ≤ k) : b k = 0 := by
    simp only [b]; rw [Nat.testBit_lt_two_pow ((mb_lt R).trans_le (Nat.pow_le_pow_right (by decide) h))]; rfl
  have bz (i r) (h : 24 ≤ r) (h' : r < 32) : b (32*i+r) = 0 := by
    have : (mb R).testBit (32*i+r) = false := by
      apply Bool.eq_false_iff.mpr; intro e
      obtain ⟨p, _, e⟩ := (mb_bit _ _).mp e
      have := p.2.isLt; omega
    simp only [b, this]; rfl
  have e : mb R = sp 1 768 b := by
    conv_lhs => rw [bits_sum (mb_lt R)]
    rw [sum_filter]; unfold sp
    refine sum_congr rfl fun k _ => ?_
    simp only [b]; cases (mb R).testBit k <;> simp
  rw [e, pop1 b1, pop2 (fun k => by have := b1 (2*k); have := b1 (2*k+1); omega), pop3, pop4]
  · refine lv_congr fun i => ?_
    have cd : (univ.filter fun j => (i, j) ∈ R).card = ∑ j : Fin 24, b (32*i.val + j.val) := by
      rw [card_filter]
      refine sum_congr rfl fun j _ => ?_
      simp only [b]
      by_cases h : (i, j) ∈ R
      · rw [if_pos h, (mb_bit_at R (i, j)).mpr h]; rfl
      · rw [if_neg h, Bool.eq_false_iff.mpr (mt (mb_bit_at R (i, j)).mp h)]; rfl
    rw [cd, Fin.sum_univ_eq_sum_range (fun j => b (32*i.val + j)) 24]
    simp only [sum_range_succ, sum_range_zero]
    ring_nf
  · intro k
    have := b1 (2*(2*(2*k))); have := b1 (2*(2*(2*k))+1); have := b1 (2*(2*(2*k)+1)); have := b1 (2*(2*(2*k)+1)+1)
    have := b1 (2*(2*(2*k+1))); have := b1 (2*(2*(2*k+1))+1); have := b1 (2*(2*(2*k+1)+1)); have := b1 (2*(2*(2*k+1)+1)+1)
    omega
  · intro k
    have h (r) (h : 24 ≤ r) (h' : r < 32) := bz k r h h'
    have h1 := h 24 (by omega) (by omega); have h2 := h 25 (by omega) (by omega); have h3 := h 26 (by omega) (by omega); have h4 := h 27 (by omega) (by omega)
    have h5 := h 28 (by omega) (by omega); have h6 := h 29 (by omega) (by omega); have h7 := h 30 (by omega) (by omega); have h8 := h 31 (by omega) (by omega)
    ring_nf at *
    omega
  · intro k
    have := b1 (2*(2*k)); have := b1 (2*(2*k)+1); have := b1 (2*(2*k+1)); have := b1 (2*(2*k+1)+1); omega
  · exact (by rw [b0 _ (by omega), b0 _ (by omega), b0 _ (by omega), b0 _ (by omega)])

/-! ### Degrees -/
abbrev dgr (G : AdjTable) (i : Vertex) : ℕ := (hood G i).card
/-- the degree word -/
def dw (G : AdjTable) : ℕ := lv (dgr G)
theorem degs_word (G : AdjTable) : T24.degs (word G) = dw G := by
  rw [word, degs_mb]; refine lv_congr fun i => ?_
  congr 1; ext j; simp
theorem dgr_lt (G : AdjTable) (i : Vertex) : dgr G i < 2^32 := (card_le_univ _).trans_lt (by decide)
theorem lane_lv {f : Vertex → ℕ} (hf : ∀ i, f i < 2^32) (v : Vertex) {c : ℕ} (hc : c ≤ 32) : (lv f >>> (v.val <<< 5)) &&& (2^c - 1) = f v % 2^c := by
  rw [shl5]; exact pl_lane inj_V hf v hc
theorem dg_dw (G : AdjTable) (h : ∀ i, dgr G i ≤ 7) (v : Vertex) : T24.dg (dw G) v.val = dgr G v := by
  change (dw G >>> (v.val <<< 5)) &&& (2^3 - 1) = _
  rw [dw, lane_lv (dgr_lt G) v (by decide), Nat.mod_eq_of_lt (by have := h v; omega)]
theorem lv_lt (f : Vertex → ℕ) (hf : ∀ i, f i < 2^32) : lv f < 2^768 := by
  apply Nat.lt_pow_two_of_testBit
  intro t ht
  apply Bool.eq_false_iff.mpr; intro e
  obtain ⟨a, h, _⟩ := (testBit_pl inj_V hf t).mp e
  have := a.isLt; simp only [eV] at h; omega
theorem dg_big (G : AdjTable) {v : ℕ} (h : 24 ≤ v) : T24.dg (dw G) v = 0 := by
  change (dw G >>> (v <<< 5)) &&& 7 = _
  have : dw G >>> (v <<< 5) = 0 := by
    rw [shl5, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((lv_lt _ (dgr_lt G)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [this, Nat.zero_and]
end P24.Walk
