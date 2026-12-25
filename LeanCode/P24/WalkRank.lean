import P24.WalkDeg
/-! # The exact meaning of the packed programs, III: ranks, neighbour matrix, pairs with common neighbours -/
namespace P24.Walk
open Finset Hull24

/-! ### Sets of vertices by degree -/
def dset (G : AdjTable) (k : ℕ) : Finset Vertex := univ.filter fun i => dgr G i = k
@[simp] theorem mem_dset {G : AdjTable} {k : ℕ} {i : Vertex} : i ∈ dset G k ↔ dgr G i = k := by simp [dset]
/-- the degrees are 0 or 4, 5, 6, 7 -/
def Dg (G : AdjTable) : Prop := ∀ i, dgr G i = 0 ∨ (4 ≤ dgr G i ∧ dgr G i ≤ 7)
theorem Dg.le {G : AdjTable} (h : Dg G) (i : Vertex) : dgr G i ≤ 7 := by rcases h i with e|e <;> omega

theorem and_ls (x : ℕ) (s : Finset Vertex) : x &&& ls s = ls (s.filter fun i => x.testBit (32 * i.val) = true) := and_bw inj_32 x s
theorem lv_bit {f : Vertex → ℕ} (hf : ∀ i, f i < 2^32) (i : Vertex) {r : ℕ} (hr : r < 32) : (lv f).testBit (32 * i.val + r) = (f i).testBit r :=
  testBit_pl_at inj_V hf i hr
theorem lv_shr_L32 {f : Vertex → ℕ} (hf : ∀ i, f i < 2^32) (c : ℕ) (hc : c < 32) :
    (lv f >>> c) &&& T24.L32 = ls (univ.filter fun i => (f i).testBit c = true) := by
  rw [L32_ls, and_ls]; refine congrArg ls ?_; ext i
  rw [mem_filter, mem_filter, Nat.testBit_shiftRight, Nat.add_comm c, lv_bit hf i hc]
theorem dw_shr_L32 (G : AdjTable) (c : ℕ) (hc : c < 32) :
    (dw G >>> c) &&& T24.L32 = ls (univ.filter fun i => (dgr G i).testBit c = true) := lv_shr_L32 (dgr_lt G) c hc
theorem dw_L32 (G : AdjTable) : dw G &&& T24.L32 = ls (univ.filter fun i => (dgr G i).testBit 0 = true) := by
  have := dw_shr_L32 G 0 (by decide); rwa [Nat.shiftRight_zero] at this
theorem deg_bits : ∀ d, (d = 0 ∨ (4 ≤ d ∧ d ≤ 7)) →
    ((d.testBit 0 = true ∧ d.testBit 1 = true ↔ d = 7) ∧ (d.testBit 1 = true ∧ d ≠ 7 ↔ d = 6) ∧ (d.testBit 0 = true ∧ d ≠ 7 ↔ d = 5) ∧
      (d.testBit 2 = true ∧ ¬(d.testBit 1 = true ∨ d.testBit 0 = true) ↔ d = 4) ∧ ((d.testBit 1 = true ∨ d.testBit 0 = true) → d.testBit 2 = true)) := by
  intro d h
  have : d < 8 := by omega
  interval_cases d <;> first | decide | omega
section
variable {G : AdjTable} (h : Dg G)
include h
theorem s7_dw : T24.s7 (dw G) = ls (dset G 7) := by
  change (dw G &&& T24.L32) &&& (dw G >>> 1) = _
  rw [dw_L32, Nat.and_comm, and_ls]; refine congrArg ls ?_; ext i
  rw [mem_filter, mem_filter, Nat.testBit_shiftRight, Nat.add_comm 1, dw, lv_bit (dgr_lt G) i (by decide), mem_dset, ← (deg_bits _ (h i)).1]
  simp
theorem s6_dw : T24.s6 (dw G) = ls (dset G 6) := by
  change ((dw G >>> 1) &&& T24.L32) - T24.s7 (dw G) = _
  rw [s7_dw h, dw_shr_L32 G 1 (by decide), ls_sub]
  · refine congrArg ls ?_; ext i
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_dset]
    exact (deg_bits _ (h i)).2.1
  · intro i hi; rw [mem_dset] at hi; rw [mem_filter, hi]; exact ⟨mem_univ _, by decide⟩
theorem s5_dw : T24.s5 (dw G) = ls (dset G 5) := by
  change (dw G &&& T24.L32) - T24.s7 (dw G) = _
  rw [s7_dw h, dw_L32, ls_sub]
  · refine congrArg ls ?_; ext i
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_dset]
    exact (deg_bits _ (h i)).2.2.1
  · intro i hi; rw [mem_dset] at hi; rw [mem_filter, hi]; exact ⟨mem_univ _, by decide⟩
theorem s4_dw : T24.s4 (dw G) = ls (dset G 4) := by
  change ((dw G >>> 2) &&& T24.L32) - (((dw G >>> 1) ||| dw G) &&& T24.L32) = _
  have e : ((dw G >>> 1) ||| dw G) &&& T24.L32 = ls (univ.filter fun i => (dgr G i).testBit 1 = true ∨ (dgr G i).testBit 0 = true) := by
    rw [Nat.and_or_distrib_right, dw_shr_L32 G 1 (by decide), dw_L32, ls_or, filter_or]
  rw [e, dw_shr_L32 G 2 (by decide), ls_sub]
  · refine congrArg ls ?_; ext i
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_dset]
    exact (deg_bits _ (h i)).2.2.2.1
  · intro i hi; rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, (deg_bits _ (h i)).2.2.2.2 hi.2⟩
end

/-! ### The numbers `s₁, s₂, s₃` of a vertex -/
def nibf (y : ℕ) : ℕ := (((y &&& 7) * 73) &&& 273) + ((((y >>> 3) &&& 7) * 73) &&& 273) <<< 12
theorem nibf_le (y : ℕ) : nibf y ≤ 1118481 := by
  unfold nibf
  have a : ((y &&& 7) * 73) &&& 273 ≤ 273 := Nat.and_le_right
  have b : ((y >>> 3 &&& 7) * 73) &&& 273 ≤ 273 := Nat.and_le_right
  rw [Nat.shiftLeft_eq]; omega
/-- sum of the degrees of the neighbours, as the program forms it -/
def tt (G : AdjTable) (i : Vertex) : ℕ :=
  4 * dgr G i + ((hood G i).filter fun j => (dgr G j).testBit 0 = true).card + 2 * ((hood G i).filter fun j => (dgr G j).testBit 1 = true).card
def r1 (G : AdjTable) (v : Vertex) : ℕ := ∑ u ∈ hood G v, dgr G u
def r2 (G : AdjTable) (v : Vertex) : ℕ := ∑ u ∈ hood G v, nibf (tt G u)
def r3 (G : AdjTable) (v : Vertex) : ℕ := ∑ u ∈ hood G v, r2 G u * r2 G u
theorem sum_mask (r : Finset Vertex) (f : Vertex → ℕ) (w : ℕ) (hw : w ≤ 24) (hf : ∀ i, f i < 2^w) :
    ((ls r * (2^w - 1)) &&& lv f) % 4294967295 = ∑ u ∈ r, f u := by
  have w2 : 2^w ≤ 2^24 := Nat.pow_le_pow_right (by decide) hw
  have w1 : 1 ≤ 2^w := Nat.one_le_two_pow
  have e (i) : (if i ∈ r then 2^w - 1 else 0) &&& f i = if i ∈ r then f i else 0 := by
    split
    · rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf i)]
    · exact Nat.zero_and _
  rw [ls_mul, lv_and (fun i => by split <;> omega) (fun i => by have := hf i; omega)]
  simp only [e]
  rw [lv_mod]
  · rw [sum_ite_mem, univ_inter]
  · refine (sum_le_card_nsmul univ _ (2^24) fun i _ => ?_).trans_lt (by decide)
    split
    · have := hf i; omega
    · omega
theorem kS_word (G : AdjTable) (h : ∀ i, dgr G i ≤ 7) (v : Vertex) : T24.kS (word G) (dw G) v.val = r1 G v := by
  change ((T24.spr (T24.row (word G) v.val) * (2^3-1)) &&& dw G) % 4294967295 = _
  rw [row_word, spr_wd, dw, sum_mask _ _ 3 (by decide) (fun i => by have := h i; omega)]; rfl
theorem col_mask (G : AdjTable) (r : Finset Vertex) :
    T24.degs (word G &&& (T24.L32 * wd r)) = lv fun i => ((hood G i).filter (· ∈ r)).card := by
  have e : T24.L32 * wd r = mb (univ ×ˢ r) := by rw [L32_eq, wd, bw_mul]; rfl
  rw [e, word, mb_and, degs_mb]; refine lv_congr fun i => ?_
  congr 1; ext j; simp
theorem nbS_word (G : AdjTable) : T24.nbS (word G) (dw G) = lv (tt G) := by
  change ((dw G <<< 2) + T24.degs (word G &&& (T24.L32 * T24.msk (dw G &&& T24.L32))))
    + (T24.degs (word G &&& (T24.L32 * T24.msk ((dw G >>> 1) &&& T24.L32))) <<< 1) = _
  rw [dw_L32, dw_shr_L32 G 1 (by decide), msk_ls, msk_ls, col_mask, col_mask, dw, lv_shl, lv_shl, lv_add, lv_add]
  refine lv_congr fun i => ?_
  simp only [Nat.shiftLeft_eq, mem_filter, mem_univ, true_and, tt]; ring
theorem tt_lt (G : AdjTable) (i : Vertex) : tt G i < 2^32 := by
  have a : dgr G i ≤ 24 := card_le_univ _
  have b := card_filter_le (hood G i) fun j => (dgr G j).testBit 0 = true
  have c := card_filter_le (hood G i) fun j => (dgr G j).testBit 1 = true
  unfold tt; unfold dgr at *; omega
theorem nib_lv {f : Vertex → ℕ} (hf : ∀ i, f i < 2^32) : T24.nib (lv f) = lv fun i => nibf (f i) := by
  change (((lv f &&& T24.L7) * 73) &&& T24.L273) + (((((lv f >>> 3) &&& T24.L7) * 73) &&& T24.L273) <<< 12) = _
  have a (y : ℕ) : y &&& 7 ≤ 7 := Nat.and_le_right
  have b (y : ℕ) : y &&& 273 ≤ 273 := Nat.and_le_right
  rw [L7_eq, L273_eq, lv_and hf (fun _ => by decide), lv_mul, lv_and (fun i => by have := a (f i); omega) (fun _ => by decide),
    lv_shr_and 3 (by decide) hf (fun _ => by decide), lv_mul, lv_and (fun i => by have := a (f i >>> 3); omega) (fun _ => by decide), lv_shl, lv_add]
  rfl
theorem kT_word (G : AdjTable) (v : Vertex) : T24.kT (word G) (dw G) v.val = r2 G v := by
  change ((T24.spr (T24.row (word G) v.val) * (2^24-1)) &&& T24.nib (T24.nbS (word G) (dw G))) % 4294967295 = _
  rw [row_word, spr_wd, nbS_word, nib_lv (tt_lt G), sum_mask _ _ 24 (by decide) (fun i => (nibf_le _).trans_lt (by decide))]; rfl
theorem bsum_wd (f : ℕ → ℕ) (n : ℕ) (r : Finset Vertex) (h : r.card ≤ n) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih r => T24.ifz r 0 ((fun b => Nat.add (f (T24.ix b)) (ih (Nat.sub r b))) (T24.low r))) n (wd r)
      = ∑ u ∈ r, f u.val := by
  induction n generalizing r with
  | zero => rw [card_eq_zero.mp (by omega : r.card = 0)]; rfl
  | succ n ih =>
    by_cases e : r = ∅
    · subst e; rfl
    obtain ⟨i, hi, e1, e2⟩ := ix_low (nonempty_iff_ne_empty.mpr e)
    simp only []
    rw [ifz_pos (mt wd_zero.mp e), e1, e2]
    change f i.val + _ = _
    have s : (wd r).sub (wd {i}) = wd (r.erase i) := by
      rw [← sdiff_singleton_eq_erase]; exact wd_sub (singleton_subset_iff.mpr hi)
    rw [s, ih _ (by rw [card_erase_of_mem hi]; omega), add_sum_erase r (fun u => f u.val) hi]
theorem kV_word (G : AdjTable) (v : Vertex) (h : dgr G v ≤ 8) : T24.kV (word G) (dw G) v.val = r3 G v := by
  have e := bsum_wd (fun u => T24.sq (T24.kT (word G) (dw G) u)) 8 (hood G v) h
  rw [← row_word] at e
  refine Eq.trans e (sum_congr rfl fun u _ => ?_)
  change T24.kT _ _ _ * T24.kT _ _ _ = _
  rw [kT_word]
theorem r1_lt (G : AdjTable) (v : Vertex) (h : ∀ i, dgr G i ≤ 7) : r1 G v ≤ 49 :=
  (sum_le_card_nsmul _ _ 7 fun i _ => h i).trans (by have := h v; simp only [smul_eq_mul]; unfold dgr at this; omega)
theorem r2_lt (G : AdjTable) (v : Vertex) (h : dgr G v ≤ 7) : r2 G v ≤ 7829367 :=
  (sum_le_card_nsmul _ _ 1118481 fun i _ => nibf_le _).trans (by simp only [smul_eq_mul]; unfold dgr at h; omega)
theorem r3_lt (G : AdjTable) (v : Vertex) (h : ∀ i, dgr G i ≤ 7) : r3 G v < 2^50 := by
  have a : r3 G v ≤ (hood G v).card • (7829367 * 7829367) := sum_le_card_nsmul _ _ _ fun i _ => Nat.mul_le_mul (r2_lt G i (h i)) (r2_lt G i (h i))
  have b := h v
  have c : (hood G v).card • (7829367 * 7829367) ≤ 7 * (7829367 * 7829367) := Nat.mul_le_mul_right _ b
  exact (a.trans c).trans_lt (by decide)
theorem row_zero_ranks (G : AdjTable) {v : ℕ} (h : 24 ≤ v) : T24.kS (word G) (dw G) v = 0 ∧ T24.kT (word G) (dw G) v = 0 := by
  constructor
  · change ((T24.spr (T24.row (word G) v) * 7) &&& dw G) % 4294967295 = 0
    rw [row_big G h, show (0:ℕ) = wd ∅ from rfl, spr_wd]
    simp [ls, wd]
  · change ((T24.spr (T24.row (word G) v) * 16777215) &&& T24.nib (T24.nbS (word G) (dw G))) % 4294967295 = 0
    rw [row_big G h, show (0:ℕ) = wd ∅ from rfl, spr_wd]
    simp [ls, wd]

/-! ### The neighbour matrix -/
def cdt (d : ℕ) : ℕ := (1 <<< ((d - 4) * 2)) + 256
theorem heads_wd (r : Finset Vertex) : (wd r * T24.K767) &&& T24.L768 = bw (fun k : Vertex => 768 * k.val) r := by
  have inj : Function.Injective fun p : VV => eV p.1 + 767 * p.2.val := fun a b h => by
    have := a.1.isLt; have := b.1.isLt; have := a.2.isLt; have := b.2.isLt; simp only [eV] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have inj' : Function.Injective fun k : Vertex => 768 * k.val := fun a b h => Fin.ext (by simp only [] at h; omega)
  rw [K767_eq, L768_eq, wd, bw_mul, and_bw inj']
  congr 1; ext i
  rw [mem_filter, testBit_bw inj]
  simp only [mem_univ, true_and, mem_product, and_true, eV, Prod.exists]
  constructor
  · rintro ⟨a, k, h, e⟩
    have := a.isLt; have := k.isLt; have := i.isLt
    have : a = i := Fin.ext (by omega)
    exact this ▸ h
  · exact fun h => ⟨i, i, h, by omega⟩
theorem heads_mul (r : Finset Vertex) (f : Vertex → ℕ) :
    bw (fun k : Vertex => 768 * k.val) r * lv f = mv fun p => if p.1 ∈ r then f p.2 else 0 := by
  unfold mv pl bw lv pl
  rw [Fintype.sum_prod_type, sum_mul, ← sum_subset (subset_univ r) (f := fun i => ∑ j : Vertex, (if i ∈ r then f j else 0) * 2^(32 * eL (i, j)))]
  · refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hi, if_true, eL, eV]
    rw [show 32 * (24 * i.val + j.val) = 768 * i.val + 32 * j.val by ring, pow_add]; ring
  · intro i _ hi; simp [hi]
theorem tm1_wd (r : Finset Vertex) (c : ℕ) : T24.tm1 (wd r) c = mv fun p => if p.1 ∈ r ∧ p.2 ∈ r then c else 0 := by
  change ((wd r * T24.K767) &&& T24.L768) * (T24.spr (wd r) * c) = _
  rw [heads_wd, spr_wd, ls_mul, heads_mul]
  refine congrArg mv (funext fun p => ?_); by_cases h : p.1 ∈ r <;> simp [h]
/-- the contribution of a vertex -/
def tm (G : AdjTable) (v : Vertex) : ℕ := T24.tm1 (wd (hood G v)) (cdt (dgr G v))
theorem tm_word (G : AdjTable) (h : ∀ i, dgr G i ≤ 7) (v : Vertex) : T24.tm (word G) (dw G) v.val = tm G v := by
  change T24.tm1 (T24.row (word G) v.val) (T24.code (T24.dg (dw G) v.val)) = _
  rw [row_word, dg_dw G h]; rfl
def nb (G : AdjTable) : ℕ := ∑ v, tm G v
theorem nbrs_word (G : AdjTable) (h : ∀ i, dgr G i ≤ 7) : T24.nbrs (word G) (dw G) = nb G := by
  have e (n : ℕ) : (Nat.rec (motive := fun _ => ℕ) 0 (fun v ih => Nat.add ih (T24.tm (word G) (dw G) v)) n : ℕ) = ∑ v ∈ range n, T24.tm (word G) (dw G) v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih]; rfl
  unfold T24.nbrs
  rw [e, ← Fin.sum_univ_eq_sum_range (fun v => T24.tm (word G) (dw G) v) 24]
  exact sum_congr rfl fun v _ => tm_word G h v
theorem mv_sum {κ : Type*} (s : Finset κ) (f : κ → VV → ℕ) : ∑ k ∈ s, mv (f k) = mv fun p => ∑ k ∈ s, f k p := by
  unfold mv pl; rw [sum_comm]; exact sum_congr rfl fun p _ => by rw [sum_mul]
theorem nb_mv (G : AdjTable) (sym : ∀ i j, G i j = G j i) :
    nb G = mv fun p => ∑ v ∈ hood G p.1 ∩ hood G p.2, cdt (dgr G v) := by
  unfold nb tm; simp only [tm1_wd]; rw [mv_sum]; refine congrArg mv (funext fun p => ?_)
  rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl; ext v; simp [sym v]
/-- only the vertices in `C` change their row or their degree -/
theorem nb_update (G H : AdjTable) (C : Finset Vertex) (h : ∀ v, v ∉ C → hood G v = hood H v) :
    nb H = nb G + ∑ v ∈ C, tm H v - ∑ v ∈ C, tm G v := by
  have a : nb G = ∑ v ∈ C, tm G v + ∑ v ∈ univ \ C, tm G v := by rw [add_comm]; exact (sum_sdiff (subset_univ C)).symm
  have b : nb H = ∑ v ∈ C, tm H v + ∑ v ∈ univ \ C, tm H v := by rw [add_comm]; exact (sum_sdiff (subset_univ C)).symm
  have c : ∑ v ∈ univ \ C, tm G v = ∑ v ∈ univ \ C, tm H v :=
    sum_congr rfl fun v hv => by unfold tm dgr; rw [h v (mem_sdiff.mp hv).2]
  omega
theorem tm_empty (G : AdjTable) (v : Vertex) (h : hood G v = ∅) : tm G v = 0 := by
  unfold tm; rw [tm1_wd, h]; simp [mv, pl]

/-! ### Pairs with common neighbours in a set -/
/-- pairs with at least one common neighbour in `r` -/
def oneC (G : AdjTable) (r : Finset Vertex) : Finset VV := univ.filter fun p => ∃ v ∈ r, G v p.1 = true ∧ G v p.2 = true
/-- pairs with at least two common neighbours in `r` -/
def twoC (G : AdjTable) (r : Finset Vertex) : Finset VV :=
  univ.filter fun p => ∃ v ∈ r, ∃ w ∈ r, v ≠ w ∧ (G v p.1 = true ∧ G v p.2 = true) ∧ G w p.1 = true ∧ G w p.2 = true
theorem sq_wd (r : Finset Vertex) : T24.spr (wd r) * wd r = mb (r ×ˢ r) := by rw [spr_wd, ls, wd, bw_mul]; rfl
theorem twos_aux (G : AdjTable) (k : ℕ → ℕ → ℕ) (n : ℕ) (S P : Finset Vertex) (h : S.card ≤ n) (d : Disjoint P S) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ o t => k o t)
     (fun _ ih S o t => T24.ifz S (k o t) ((fun b => (fun q => ih (Nat.sub S b) (Nat.lor o q) (Nat.lor t (Nat.land o q))) ((fun r => Nat.mul (T24.spr r) r) (T24.row (word G) (T24.ix b)))) (T24.low S)))
     n (wd S) (mb (oneC G P)) (mb (twoC G P)) = k (mb (oneC G (P ∪ S))) (mb (twoC G (P ∪ S))) := by
  induction n generalizing S P with
  | zero => rw [card_eq_zero.mp (by omega : S.card = 0), union_empty]; rfl
  | succ n ih =>
    by_cases e : S = ∅
    · subst e; rw [union_empty]; rfl
    obtain ⟨i, hi, e1, e2⟩ := ix_low (nonempty_iff_ne_empty.mpr e)
    simp only []
    rw [ifz_pos (mt wd_zero.mp e), e1, e2, row_word]
    have s : (wd S).sub (wd {i}) = wd (S.erase i) := by
      rw [← sdiff_singleton_eq_erase]; exact wd_sub (singleton_subset_iff.mpr hi)
    have q : (T24.spr (wd (hood G i))).mul (wd (hood G i)) = mb (hood G i ×ˢ hood G i) := sq_wd _
    have iP : i ∉ P := fun h => disjoint_left.mp d h hi
    have a : (mb (oneC G P)).lor (mb (hood G i ×ˢ hood G i)) = mb (oneC G (insert i P)) := by
      change mb _ ||| mb _ = _
      rw [mb_or]; congr 1; ext p
      simp only [oneC, mem_union, mem_filter, mem_univ, true_and, mem_product, hood_mem, mem_insert, exists_eq_or_imp]; exact or_comm
    have b : (mb (twoC G P)).lor ((mb (oneC G P)).land (mb (hood G i ×ˢ hood G i))) = mb (twoC G (insert i P)) := by
      change mb _ ||| (mb _ &&& mb _) = _
      rw [mb_and, mb_or]; congr 1; ext p
      simp only [oneC, twoC, mem_union, mem_inter, mem_filter, mem_univ, true_and, mem_product, hood_mem]
      constructor
      · rintro (⟨v, hv, w, hw, r⟩|⟨⟨v, hv, r⟩, r'⟩)
        · exact ⟨v, mem_insert_of_mem hv, w, mem_insert_of_mem hw, r⟩
        · exact ⟨v, mem_insert_of_mem hv, i, mem_insert_self _ _, fun e => iP (e ▸ hv), r, r'⟩
      · rintro ⟨v, hv, w, hw, ne, r, r'⟩
        rcases mem_insert.mp hv with e3|hv'
        · rcases mem_insert.mp hw with e4|hw'
          · exact absurd (e3.trans e4.symm) ne
          · exact .inr ⟨⟨w, hw', r'⟩, e3 ▸ r⟩
        · rcases mem_insert.mp hw with e4|hw'
          · exact .inr ⟨⟨v, hv', r⟩, e4 ▸ r'⟩
          · exact .inl ⟨v, hv', w, hw', ne, r, r'⟩
    rw [s, q, a, b, ih _ _ (by rw [card_erase_of_mem hi]; omega)]
    · have : insert i P ∪ S.erase i = P ∪ S := by
        ext x; simp only [mem_union, mem_insert, mem_erase]
        by_cases x' : x = i
        · subst x'; simp [hi]
        · simp [x']
      rw [this]
    · rw [disjoint_left] at d ⊢
      intro x hx hy
      rcases mem_insert.mp hx with rfl|hx
      · exact (mem_erase.mp hy).1 rfl
      · exact d hx (mem_erase.mp hy).2
theorem twos_word (G : AdjTable) (S : Finset Vertex) (k : ℕ → ℕ → ℕ) : T24.twos (word G) (wd S) k = k (mb (oneC G S)) (mb (twoC G S)) := by
  have z : oneC G ∅ = ∅ := by ext; simp [oneC]
  have z' : twoC G ∅ = ∅ := by ext; simp [twoC]
  have := twos_aux G k 24 S ∅ ((card_le_univ _).trans (by decide)) (disjoint_empty_left _)
  rw [z, z', empty_union] at this
  exact this
end P24.Walk
