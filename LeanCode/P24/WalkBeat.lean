import P24.WalkScore
/-! # `beat4` and `beat7` compute a score of the interface -/
namespace P24.Walk
open Finset Hull24

/-! ### Packed tables -/
/-- row `r` of a table with rows of 768 bits -/
def ent (x r : ℕ) : ℕ := (x >>> (768 * r)) % 2^768
theorem digits (x w M : ℕ) (h : x < 2^(w*M)) : x = ∑ r ∈ range M, (x >>> (w*r)) % 2^w * 2^(w*r) := by
  induction M generalizing x with
  | zero => simpa using h
  | succ M ih =>
    have a : x % 2^(w*M) = ∑ r ∈ range M, (x >>> (w*r)) % 2^w * 2^(w*r) := by
      rw [ih (x % 2^(w*M)) (Nat.mod_lt _ (by positivity))]
      refine sum_congr rfl fun r hr => ?_
      have hr := mem_range.mp hr
      congr 1
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
      by_cases ht : t < w
      · have : w * r + t < w * M := by nlinarith
        simp [ht, this]
      · simp [ht]
    have b : (x >>> (w*M)) % 2^w = x / 2^(w*M) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [show w + w*M = w*(M+1) by ring]
    rw [sum_range_succ, ← a, b, mul_comm (x / _)]; exact (Nat.mod_add_div _ _).symm
/-- the table for the second label `l` has `M` rows of numbers below `2^31` -/
def Okt (tb : ℕ → ℕ) (n M : ℕ) : Prop := ∀ l < n, tb l < 2^(768*M) ∧ ∀ r < M, ent (tb l) r < 2^31
theorem M768_eq : T24.M768 = 2^768 - 1 := by decide +kernel
section
variable {tb : ℕ → ℕ} {n M : ℕ} (ok : Okt tb n M) {a : Vertex → ℕ} (ha : ∀ i, a i < n)
include ok ha
theorem okt_lt (i : Vertex) {r : ℕ} (hr : r < M) : ent (tb (a i)) r < 2^32 := ((ok _ (ha i)).2 r hr).trans (by norm_num)
theorem tab_sum : ∑ l ∈ range n, ls (univ.filter fun i => a i = l) * tb l = pl 768 (Fin.val : Fin M → ℕ) fun r => lv fun i => ent (tb (a i)) r := by
  have e (l : ℕ) : ls (univ.filter fun i => a i = l) * tb l = ∑ i : Vertex, if a i = l then 2^(32*i.val) * tb l else 0 := by
    unfold ls bw; rw [sum_mul, sum_filter]; exact sum_congr rfl fun i _ => rfl
  simp only [e]
  rw [sum_comm]
  have f (i : Vertex) : (∑ l ∈ range n, if a i = l then 2^(32*i.val) * tb l else 0) = 2^(32*i.val) * tb (a i) := by
    rw [sum_ite_eq, if_pos (mem_range.mpr (ha i))]
  simp only [f]
  have g (i : Vertex) : 2^(32*i.val) * tb (a i) = ∑ r : Fin M, ent (tb (a i)) r * 2^(32*i.val) * 2^(768 * r.val) := by
    conv_lhs => rw [digits (tb (a i)) 768 M (ok _ (ha i)).1]
    rw [mul_sum, Fin.sum_univ_eq_sum_range (fun r => ent (tb (a i)) r * 2^(32*i.val) * 2^(768 * r)) M]
    exact sum_congr rfl fun r _ => by unfold ent; ring
  simp only [g]
  rw [sum_comm]; unfold pl lv
  refine sum_congr rfl fun r _ => ?_
  unfold pl; rw [sum_mul]; rfl
theorem tab_lane {r : ℕ} (hr : r < M) : (∑ l ∈ range n, ls (univ.filter fun i => a i = l) * tb l) >>> (768 * r) &&& T24.M768 = lv fun i => ent (tb (a i)) r := by
  rw [tab_sum ok ha, M768_eq]
  have b (r : Fin M) : lv (fun i => ent (tb (a i)) r) < 2^768 := lv_lt _ fun i => okt_lt ok ha i r.isLt
  have := pl_lane (w := 768) (e := (Fin.val : Fin M → ℕ)) Fin.val_injective b ⟨r, hr⟩ (c := 768) le_rfl
  rw [this, Nat.mod_eq_of_lt (b ⟨r, hr⟩)]
end
/-- the price matrix of a price with number `t` -/
def Wm (tb : ℕ → ℕ) (n : ℕ) (a : Vertex → ℕ) (t : ℕ) (p : VV) : ℕ := ent (tb (a p.2)) (t * n + a p.1)
theorem Wm_lt {tb : ℕ → ℕ} {n T : ℕ} (ok : Okt tb n (T*n)) {a : Vertex → ℕ} (ha : ∀ i, a i < n) {t : ℕ} (ht : t < T) (p : VV) : Wm tb n a t p < 2^31 := by
  refine (ok _ (ha _)).2 _ ?_
  have := ha p.1; have : (t+1) * n ≤ T * n := Nat.mul_le_mul_right _ ht; nlinarith
/-- vertices with label `l` -/
def lab (a : Vertex → ℕ) (l : ℕ) : Finset Vertex := univ.filter fun i => a i = l
@[simp] theorem mem_lab {a : Vertex → ℕ} {l : ℕ} {i : Vertex} : i ∈ lab a l ↔ a i = l := by simp [lab]
theorem head_mul (r : Finset Vertex) (f : Vertex → ℕ) : lv f * T24.cl (ls r) = mv fun p => if p.1 ∈ r then f p.2 else 0 := by
  rw [cl_ls, mul_comm, heads_mul]
theorem lane_shift (R t c l : ℕ) (h : t = 768 * c) : (R >>> t) >>> (768 * l) = R >>> (768 * (c + l)) := by
  rw [← Nat.shiftRight_add, h, Nat.mul_add]
theorem p4_eq {tb : ℕ → ℕ} {T : ℕ} (ok : Okt tb 4 (T*4)) {a : Vertex → ℕ} (ha : ∀ i, a i < 4) {R : ℕ}
    (hR : R = ∑ l ∈ range 4, ls (lab a l) * tb l) (t : ℕ) (ht : t < T) :
    T24.p4 (T24.cl (ls (lab a 0))) (T24.cl (ls (lab a 1))) (T24.cl (ls (lab a 2))) (T24.cl (ls (lab a 3))) (R >>> (3072 * t)) = mv (Wm tb 4 a t) := by
  have L (l : ℕ) (hl : l < 4) : (R >>> (3072 * t)) >>> (768 * l) &&& T24.M768 = lv fun i => ent (tb (a i)) (t * 4 + l) := by
    rw [lane_shift _ _ (t*4) l (by ring), hR]; exact tab_lane ok ha (by omega)
  have L0 := L 0 (by norm_num); have L1 := L 1 (by norm_num); have L2 := L 2 (by norm_num); have L3 := L 3 (by norm_num)
  rw [mul_zero, Nat.shiftRight_zero] at L0
  change ((R >>> (3072 * t) &&& T24.M768) * _ + ((R >>> (3072 * t)) >>> (768 * 1) &&& T24.M768) * _) + (((R >>> (3072 * t)) >>> (768 * 2) &&& T24.M768) * _ + ((R >>> (3072 * t)) >>> (768 * 3) &&& T24.M768) * _) = _
  rw [L0, L1, L2, L3]; simp only [head_mul, mv_add]
  refine mv_congr fun p => ?_
  simp only [mem_lab, Wm]
  have := ha p.1
  interval_cases h : a p.1 <;> simp
theorem p7_eq {tb : ℕ → ℕ} {T : ℕ} (ok : Okt tb 7 (T*7)) {a : Vertex → ℕ} (ha : ∀ i, a i < 7) {R : ℕ}
    (hR : R = ∑ l ∈ range 7, ls (lab a l) * tb l) (t : ℕ) (ht : t < T) :
    T24.p7 (T24.cl (ls (lab a 0))) (T24.cl (ls (lab a 1))) (T24.cl (ls (lab a 2))) (T24.cl (ls (lab a 3))) (T24.cl (ls (lab a 4)))
      (T24.cl (ls (lab a 5))) (T24.cl (ls (lab a 6))) (R >>> (5376 * t)) = mv (Wm tb 7 a t) := by
  have L (l : ℕ) (hl : l < 7) : (R >>> (5376 * t)) >>> (768 * l) &&& T24.M768 = lv fun i => ent (tb (a i)) (t * 7 + l) := by
    rw [lane_shift _ _ (t*7) l (by ring), hR]; exact tab_lane ok ha (by omega)
  have L0 := L 0 (by norm_num); have L1 := L 1 (by norm_num); have L2 := L 2 (by norm_num); have L3 := L 3 (by norm_num)
  have L4 := L 4 (by norm_num); have L5 := L 5 (by norm_num); have L6 := L 6 (by norm_num)
  rw [mul_zero, Nat.shiftRight_zero] at L0
  change (((R >>> (5376 * t) &&& T24.M768) * _ + ((R >>> (5376 * t)) >>> (768 * 1) &&& T24.M768) * _) + (((R >>> (5376 * t)) >>> (768 * 2) &&& T24.M768) * _ + ((R >>> (5376 * t)) >>> (768 * 3) &&& T24.M768) * _))
    + ((((R >>> (5376 * t)) >>> (768 * 4) &&& T24.M768) * _) + ((((R >>> (5376 * t)) >>> (768 * 5) &&& T24.M768) * _) + (((R >>> (5376 * t)) >>> (768 * 6) &&& T24.M768) * _))) = _
  rw [L0, L1, L2, L3, L4, L5, L6]; simp only [head_mul, mv_add]
  refine mv_congr fun p => ?_
  simp only [mem_lab, Wm]
  have := ha p.1
  interval_cases h : a p.1 <;> simp

/-! ### Multiplicities -/
/-- number of the vertices of `C` with label `l` -/
def mul (a : Vertex → ℕ) (C : Finset Vertex) (l : ℕ) : ℕ := (C.filter fun v => a v = l).card
theorem mul_le (a : Vertex → ℕ) (C : Finset Vertex) (l : ℕ) : mul a C l ≤ C.card := card_filter_le _ _
theorem sum_lab {n : ℕ} {a : Vertex → ℕ} (ha : ∀ i, a i < n) (C : Finset Vertex) (f : ℕ → ℕ) : ∑ v ∈ C, f (a v) = ∑ l ∈ range n, mul a C l * f l := by
  rw [← sum_fiberwise_of_maps_to (s := C) (t := range n) (g := a) fun i _ => mem_range.mpr (ha i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2] : ∀ v ∈ C.filter fun v => a v = l, f (a v) = f l), sum_const, smul_eq_mul]; rfl
/-- lane of the matrix of common neighbours -/
def smat (n : ℕ) (a : Vertex → ℕ) (C : Finset Vertex) : ℕ := ∑ v ∈ C, (4^(a v) + 4^n)
theorem smat_digits {n : ℕ} {a : Vertex → ℕ} (ha : ∀ i, a i < n) (C : Finset Vertex) :
    smat n a C = sp 2 (n+1) fun l => if l < n then mul a C l else C.card := by
  unfold smat; rw [sum_add_distrib, sum_lab ha C fun l => 4^l, sum_const, smul_eq_mul]
  rw [sp_pl]; unfold pl
  rw [Fin.sum_univ_eq_sum_range (fun l => (if l < n then mul a C l else C.card) * 2^(2*l)) (n+1), sum_range_succ, if_neg (lt_irrefl n), pow_mul]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [if_pos (mem_range.mp hl), pow_mul]; norm_num
theorem smat_bit {n : ℕ} {a : Vertex → ℕ} (ha : ∀ i, a i < n) {C : Finset Vertex} (h : C.card ≤ 3) {l r : ℕ} (hl : l < n + 1) (hr : r < 2) :
    (smat n a C).testBit (2*l+r) = (if l < n then mul a C l else C.card).testBit r := by
  rw [smat_digits ha, sp_pl]
  exact testBit_pl_at (w := 2) (e := (Fin.val : Fin (n+1) → ℕ)) Fin.val_injective (f := fun l => if l.val < n then mul a C l else C.card)
    (fun l => by have := mul_le a C l; split_ifs <;> omega) ⟨l, hl⟩ hr
theorem two_bits {x : ℕ} (h : x ≤ 3) : (if x.testBit 0 = true then 1 else 0) + 2 * (if x.testBit 1 = true then 1 else 0) = x := by
  interval_cases x <;> decide

/-! ### The score -/
/-- the pairs of different nonadjacent vertices -/
def nonE (G : AdjTable) : Finset VV := (univ.filter fun p => p.1 ≠ p.2) \ dart G
/-- the common neighbours of a pair -/
def cm (G : AdjTable) (p : VV) : Finset Vertex := hood G p.1 ∩ hood G p.2
structure Com23 (G : AdjTable) : Prop where
  loop : ∀ i, G i i = false
  non : ∀ i j, i ≠ j → G i j = false → (hood G i ∩ hood G j).card ≤ 3
  adj : ∀ i j, G i j = true → (hood G i ∩ hood G j).card ≤ 2
theorem mem_nonE {G : AdjTable} {p : VV} : p ∈ nonE G ↔ p.1 ≠ p.2 ∧ G p.1 p.2 = false := by simp [nonE]
theorem smat_lt {n : ℕ} (hn : n ≤ 7) {a : Vertex → ℕ} (ha : ∀ i, a i < n) (C : Finset Vertex) : smat n a C < 2^32 := by
  calc smat n a C ≤ ∑ _v ∈ C, 2 * 4^7 := sum_le_sum fun v _ => by
        have h1 : 4^(a v) ≤ 4^7 := Nat.pow_le_pow_right (by norm_num) (by have := ha v; omega)
        have h2 : 4^n ≤ 4^7 := Nat.pow_le_pow_right (by norm_num) hn
        omega
    _ ≤ 24 * (2 * 4^7) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ C)
    _ < 2^32 := by norm_num
/-- the lane of a pair -/
def lane (tb : ℕ → ℕ) (n : ℕ) (G : AdjTable) (a : Vertex → ℕ) (p : VV) : ℕ :=
  if p ∈ nonE G then Wm tb n a (cm G p).card p else if p ∈ dart G then ∑ v ∈ cm G p, Wm tb n a (4 + a v) p else 0
section
variable {tb : ℕ → ℕ} {n : ℕ} {G : AdjTable} {a : Vertex → ℕ} (ok : Okt tb n ((4+n)*n)) (hn : n ≤ 7) (ha : ∀ i, a i < n) (cG : Com23 G)
include ok ha cG
theorem lane_lt (p : VV) : lane tb n G a p < 2^32 := by
  unfold lane; split_ifs with h1 h2
  · obtain ⟨h, k⟩ := mem_nonE.mp h1
    have := cG.non _ _ h k
    exact (Wm_lt ok ha (by unfold cm; omega) p).trans (by norm_num)
  · have := cG.adj _ _ (mem_dart.mp h2)
    calc _ ≤ ∑ _v ∈ cm G p, (2^31 - 1) := sum_le_sum fun v _ => Nat.le_sub_one_of_lt (Wm_lt ok ha (by have := ha v; omega) p)
      _ < 2^32 := by rw [sum_const, smul_eq_mul]; unfold cm; omega
  · norm_num
include hn
theorem bits_non {S : ℕ} (hS : S = mv fun p => smat n a (cm G p)) {r : ℕ} (hr : r < 2) :
    (S >>> (2 * n + r)) &&& ms (nonE G) = ms ((nonE G).filter fun p => (cm G p).card.testBit r = true) := by
  rw [hS, mv_shr_ms (fun p => smat_lt hn ha _) _ (by omega)]
  refine congrArg ms (filter_congr fun p hp => ?_)
  obtain ⟨h, k⟩ := mem_nonE.mp hp
  rw [smat_bit ha (C := cm G p) (cG.non _ _ h k) (lt_add_one n) hr, if_neg (lt_irrefl n)]
theorem bits_adj {S : ℕ} (hS : S = mv fun p => smat n a (cm G p)) {l r : ℕ} (hl : l < n) (hr : r < 2) :
    (S >>> (2 * l + r)) &&& ms (dart G) = ms ((dart G).filter fun p => (mul a (cm G p) l).testBit r = true) := by
  rw [hS, mv_shr_ms (fun p => smat_lt hn ha _) _ (by omega)]
  refine congrArg ms (filter_congr fun p hp => ?_)
  rw [smat_bit ha (C := cm G p) ((cG.adj _ _ (mem_dart.mp hp)).trans (by norm_num)) (by omega) hr, if_pos hl]
/-- the part of the pairs with a common neighbour of label `l` -/
theorem face_part {S : ℕ} (hS : S = mv fun p => smat n a (cm G p)) {l : ℕ} (hl : l < n) :
    T24.pick2 ((S >>> (2 * l)) &&& ms (dart G)) ((S >>> (2 * l + 1)) &&& ms (dart G)) (mv (Wm tb n a (4 + l)))
      = mv fun p => if p ∈ dart G then mul a (cm G p) l * Wm tb n a (4 + l) p else 0 := by
  have h0 := bits_adj ok hn ha cG hS hl (r := 0) (by norm_num)
  rw [add_zero] at h0
  rw [h0, bits_adj ok hn ha cG hS hl (r := 1) (by norm_num), pick2_ms _ _ fun p => (Wm_lt ok ha (by omega) p).trans (by norm_num)]
  refine mv_congr fun p => ?_
  by_cases h : p ∈ dart G
  · have := mul_le a (cm G p) l
    have k := cG.adj _ _ (mem_dart.mp h)
    simp only [mem_filter, h, true_and, if_true]
    rw [two_bits]; unfold cm at this ⊢; omega
  · simp [h]
omit ha in
theorem non_part {S : ℕ} (ha : ∀ i, a i < n) (hS : S = mv fun p => smat n a (cm G p)) :
    let N := ms (nonE G); let b0 := (S >>> (2 * n)) &&& N; let b1 := (S >>> (2 * n + 1)) &&& N
    (T24.pick (N - (b0 ||| b1)) (mv (Wm tb n a 0)) + T24.pick (b0 - (b0 &&& b1)) (mv (Wm tb n a 1)))
      + (T24.pick (b1 - (b0 &&& b1)) (mv (Wm tb n a 2)) + T24.pick (b0 &&& b1) (mv (Wm tb n a 3)))
      = mv fun p => if p ∈ nonE G then Wm tb n a (cm G p).card p else 0 := by
  intro N b0 b1
  have h0 : b0 = ms ((nonE G).filter fun p => (cm G p).card.testBit 0 = true) := bits_non ok hn ha cG hS (r := 0) (by norm_num)
  have h1 : b1 = ms ((nonE G).filter fun p => (cm G p).card.testBit 1 = true) := bits_non ok hn ha cG hS (r := 1) (by norm_num)
  have W (t : ℕ) (ht : t < 4) (p : VV) : Wm tb n a t p < 2^32 := (Wm_lt ok ha (by omega) p).trans (by norm_num)
  have s0 : (nonE G).filter (fun p => (cm G p).card.testBit 0 = true) ∪ (nonE G).filter (fun p => (cm G p).card.testBit 1 = true) ⊆ nonE G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [h0, h1, ms_or, ms_and, show N = ms (nonE G) from rfl, ms_sub s0, ms_sub inter_subset_left, ms_sub inter_subset_right,
    pick_ms _ (W 0 (by norm_num)), pick_ms _ (W 1 (by norm_num)), pick_ms _ (W 2 (by norm_num)), pick_ms _ (W 3 (by norm_num)), mv_add, mv_add, mv_add]
  refine mv_congr fun p => ?_
  by_cases h : p ∈ nonE G
  · obtain ⟨h2, k⟩ := mem_nonE.mp h
    have := cG.non _ _ h2 k
    simp only [mem_sdiff, mem_union, mem_inter, mem_filter, h, true_and, if_true]
    change (cm G p).card ≤ 3 at this
    generalize (cm G p).card = c at this ⊢
    interval_cases c <;> simp [show Nat.testBit 0 0 = false from rfl, show Nat.testBit 1 0 = true from rfl, show Nat.testBit 1 1 = false from rfl,
      show Nat.testBit 2 0 = false from rfl, show Nat.testBit 2 1 = true from rfl, show Nat.testBit 3 0 = true from rfl, show Nat.testBit 3 1 = true from rfl]
  · simp [h]
theorem lane_sum (p : VV) : lane tb n G a p = (if p ∈ nonE G then Wm tb n a (cm G p).card p else 0)
    + ∑ l ∈ range n, if p ∈ dart G then mul a (cm G p) l * Wm tb n a (4 + l) p else 0 := by
  unfold lane
  by_cases h1 : p ∈ nonE G
  · have h2 : p ∉ dart G := by rw [mem_dart, (mem_nonE.mp h1).2]; simp
    simp [h1, h2]
  · rw [if_neg h1, if_neg h1, zero_add]
    by_cases h2 : p ∈ dart G
    · simp only [h2, if_true]; exact sum_lab ha (cm G p) fun l => Wm tb n a (4 + l) p
    · simp [h2]
end
theorem LN_sub (G : AdjTable) (loop : ∀ i, G i i = false) : T24.LN - ms (dart G) = ms (nonE G) := by
  rw [LN_ms, ms_sub]; · rfl
  intro p hp
  rw [mem_filter]; refine ⟨mem_univ _, fun h => ?_⟩
  have := mem_dart.mp hp; rw [h, loop] at this; exact Bool.noConfusion this
theorem sc4_form (c0 c1 c2 c3 E S R : ℕ) : T24.sc4 c0 c1 c2 c3 E S R = T24.total
   ((((T24.pick (T24.LN - E - (((S >>> 8) &&& (T24.LN - E)) ||| ((S >>> 9) &&& (T24.LN - E)))) (T24.p4 c0 c1 c2 c3 R)
      + T24.pick (((S >>> 8) &&& (T24.LN - E)) - (((S >>> 8) &&& (T24.LN - E)) &&& ((S >>> 9) &&& (T24.LN - E)))) (T24.p4 c0 c1 c2 c3 (R >>> 3072)))
    + (T24.pick (((S >>> 9) &&& (T24.LN - E)) - (((S >>> 8) &&& (T24.LN - E)) &&& ((S >>> 9) &&& (T24.LN - E)))) (T24.p4 c0 c1 c2 c3 (R >>> 6144))
      + T24.pick (((S >>> 8) &&& (T24.LN - E)) &&& ((S >>> 9) &&& (T24.LN - E))) (T24.p4 c0 c1 c2 c3 (R >>> 9216))))
    + (T24.pick2 (S &&& E) ((S >>> 1) &&& E) (T24.p4 c0 c1 c2 c3 (R >>> 12288)) + T24.pick2 ((S >>> 2) &&& E) ((S >>> 3) &&& E) (T24.p4 c0 c1 c2 c3 (R >>> 15360))))
    + (T24.pick2 ((S >>> 4) &&& E) ((S >>> 5) &&& E) (T24.p4 c0 c1 c2 c3 (R >>> 18432)) + T24.pick2 ((S >>> 6) &&& E) ((S >>> 7) &&& E) (T24.p4 c0 c1 c2 c3 (R >>> 21504)))) := rfl
theorem sc4_eq {tb : ℕ → ℕ} {G : AdjTable} {a : Vertex → ℕ} (ok : Okt tb 4 (8*4)) (ha : ∀ i, a i < 4) (cG : Com23 G) {R : ℕ}
    (hR : R = ∑ l ∈ range 4, ls (lab a l) * tb l) :
    T24.sc4 (T24.cl (ls (lab a 0))) (T24.cl (ls (lab a 1))) (T24.cl (ls (lab a 2))) (T24.cl (ls (lab a 3))) (T24.edg (word G))
      (mv fun p => smat 4 a (cm G p)) R = ∑ p, lane tb 4 G a p := by
  rw [← total_mv (lane_lt ok ha cG), sc4_form, edg_word, LN_sub G cG.loop]
  set S := mv fun p => smat 4 a (cm G p) with hS
  set c0 := T24.cl (ls (lab a 0)) with h0
  set c1 := T24.cl (ls (lab a 1)) with h1
  set c2 := T24.cl (ls (lab a 2)) with h2
  set c3 := T24.cl (ls (lab a 3)) with h3
  have P (s t : ℕ) (hs : s = 3072 * t) (ht : t < 8) : T24.p4 c0 c1 c2 c3 (R >>> s) = mv (Wm tb 4 a t) := by rw [hs]; exact p4_eq ok ha hR t ht
  have P0 := P 0 0 rfl (by norm_num)
  rw [Nat.shiftRight_zero] at P0
  have F (s s' l t : ℕ) (hs : s = 2 * l) (hs' : s' = 2 * l + 1) (ht : t = 4 + l) (hl : l < 4) :
      T24.pick2 ((S >>> s) &&& ms (dart G)) ((S >>> s') &&& ms (dart G)) (mv (Wm tb 4 a t)) = mv fun p => if p ∈ dart G then mul a (cm G p) l * Wm tb 4 a (4 + l) p else 0 := by
    rw [hs, hs', ht]; exact face_part ok (by norm_num) ha cG hS hl
  have F0 := F 0 1 0 4 rfl rfl rfl (by norm_num)
  rw [Nat.shiftRight_zero] at F0
  have Z := non_part ok (by norm_num) cG ha hS
  dsimp only at Z
  rw [show 2 * 4 + 1 = 9 from rfl, show 2 * 4 = 8 from rfl] at Z
  rw [P0, P 3072 1 rfl (by norm_num), P 6144 2 rfl (by norm_num), P 9216 3 rfl (by norm_num), P 12288 4 rfl (by norm_num), P 15360 5 rfl (by norm_num),
    P 18432 6 rfl (by norm_num), P 21504 7 rfl (by norm_num), F0, F 2 3 1 5 rfl rfl rfl (by norm_num), F 4 5 2 6 rfl rfl rfl (by norm_num), F 6 7 3 7 rfl rfl rfl (by norm_num), Z]
  refine congrArg T24.total ?_
  simp only [mv_add]
  refine mv_congr fun p => ?_
  rw [lane_sum ok (by norm_num) ha cG p]
  simp only [sum_range_succ, sum_range_zero]; ring
theorem sc7a_form (c0 c1 c2 c3 c4 c5 c6 E S R N : ℕ) : T24.sc7a c0 c1 c2 c3 c4 c5 c6 E S R N = T24.total
   ((((T24.pick (N - (((S >>> 14) &&& N) ||| ((S >>> 15) &&& N))) (T24.p7 c0 c1 c2 c3 c4 c5 c6 R)
      + T24.pick (((S >>> 14) &&& N) - (((S >>> 14) &&& N) &&& ((S >>> 15) &&& N))) (T24.p7 c0 c1 c2 c3 c4 c5 c6 (R >>> 5376)))
    + (T24.pick (((S >>> 15) &&& N) - (((S >>> 14) &&& N) &&& ((S >>> 15) &&& N))) (T24.p7 c0 c1 c2 c3 c4 c5 c6 (R >>> 10752))
      + T24.pick (((S >>> 14) &&& N) &&& ((S >>> 15) &&& N)) (T24.p7 c0 c1 c2 c3 c4 c5 c6 (R >>> 16128))))
    + ((T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 0 + T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 1) + (T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 2 + T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 3)))
    + ((T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 4 + T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 5) + T24.f7 c0 c1 c2 c3 c4 c5 c6 E S R 6)) := rfl
theorem sc7a_eq {tb : ℕ → ℕ} {G : AdjTable} {a : Vertex → ℕ} (ok : Okt tb 7 (11*7)) (ha : ∀ i, a i < 7) (cG : Com23 G) {R : ℕ}
    (hR : R = ∑ l ∈ range 7, ls (lab a l) * tb l) :
    T24.sc7a (T24.cl (ls (lab a 0))) (T24.cl (ls (lab a 1))) (T24.cl (ls (lab a 2))) (T24.cl (ls (lab a 3))) (T24.cl (ls (lab a 4))) (T24.cl (ls (lab a 5)))
      (T24.cl (ls (lab a 6))) (T24.edg (word G)) (mv fun p => smat 7 a (cm G p)) R (T24.LN - T24.edg (word G)) = ∑ p, lane tb 7 G a p := by
  rw [← total_mv (lane_lt ok ha cG), sc7a_form, edg_word, LN_sub G cG.loop]
  set S := mv fun p => smat 7 a (cm G p) with hS
  set c0 := T24.cl (ls (lab a 0)) with h0
  set c1 := T24.cl (ls (lab a 1)) with h1
  set c2 := T24.cl (ls (lab a 2)) with h2
  set c3 := T24.cl (ls (lab a 3)) with h3
  set c4 := T24.cl (ls (lab a 4)) with h4
  set c5 := T24.cl (ls (lab a 5)) with h5
  set c6 := T24.cl (ls (lab a 6)) with h6
  have P (s t : ℕ) (hs : s = 5376 * t) (ht : t < 11) : T24.p7 c0 c1 c2 c3 c4 c5 c6 (R >>> s) = mv (Wm tb 7 a t) := by rw [hs]; exact p7_eq ok ha hR t ht
  have P0 := P 0 0 rfl (by norm_num)
  rw [Nat.shiftRight_zero] at P0
  have F (l : ℕ) (hl : l < 7) : T24.f7 c0 c1 c2 c3 c4 c5 c6 (ms (dart G)) S R l = mv fun p => if p ∈ dart G then mul a (cm G p) l * Wm tb 7 a (4 + l) p else 0 := by
    rw [← face_part ok (by norm_num) ha cG hS hl, ← P ((l+4)*5376) (4+l) (by ring) (by omega), mul_comm 2 l]; rfl
  have Z := non_part ok (by norm_num) cG ha hS
  dsimp only at Z
  rw [show 2 * 7 + 1 = 15 from rfl, show 2 * 7 = 14 from rfl] at Z
  rw [P0, P 5376 1 rfl (by norm_num), P 10752 2 rfl (by norm_num), P 16128 3 rfl (by norm_num), F 0 (by norm_num), F 1 (by norm_num), F 2 (by norm_num),
    F 3 (by norm_num), F 4 (by norm_num), F 5 (by norm_num), F 6 (by norm_num), Z]
  refine congrArg T24.total ?_
  simp only [mv_add]
  refine mv_congr fun p => ?_
  rw [lane_sum ok (by norm_num) ha cG p]
  simp only [sum_range_succ, sum_range_zero]; ring
theorem nbrX_word (G : AdjTable) (sym : ∀ i j, G i j = G j i) {f : Vertex → ℕ} (hf : ∀ v, f v < 2^16) :
    T24.nbrX (word G) (lv f) = mv fun p => ∑ v ∈ cm G p, f v := by
  have e (n : ℕ) : (Nat.rec (motive := fun _ => ℕ) 0 (fun v ih => Nat.add ih (T24.tm1 (T24.row (word G) v) (Nat.land (Nat.shiftRight (lv f) (Nat.shiftLeft v 5)) 65535))) n : ℕ)
      = ∑ v ∈ range n, T24.tm1 (T24.row (word G) v) ((lv f >>> (v <<< 5)) &&& 65535) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih]; rfl
  unfold T24.nbrX
  rw [e, ← Fin.sum_univ_eq_sum_range (fun v => T24.tm1 (T24.row (word G) v) ((lv f >>> (v <<< 5)) &&& 65535)) 24]
  have g (v : Vertex) : T24.tm1 (T24.row (word G) v.val) ((lv f >>> (v.val <<< 5)) &&& 65535) = mv fun p => if p.1 ∈ hood G v ∧ p.2 ∈ hood G v then f v else 0 := by
    rw [row_word, show 65535 = 2^16 - 1 from rfl, lane_lv (fun i => (hf i).trans (by norm_num)) v (by norm_num), Nat.mod_eq_of_lt (hf v), tm1_wd]
  rw [sum_congr rfl fun v _ => g v, mv_sum]
  refine mv_congr fun p => ?_
  rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
  ext v; simp [sym v, cm]
theorem codes_lv {a : Vertex → ℕ} (ha : ∀ i, a i < 7) : T24.codes7 (ls (lab a 0)) (ls (lab a 1)) (ls (lab a 2)) (ls (lab a 3)) (ls (lab a 4)) (ls (lab a 5)) (ls (lab a 6))
    = lv fun v => 4^(a v) + 4^7 := by
  change (((ls _ + (ls _ <<< 2)) + ((ls _ <<< 4) + (ls _ <<< 6))) + ((ls _ <<< 8) + ((ls _ <<< 10) + (ls _ <<< 12)))) + (T24.L32 <<< 14) = _
  rw [L32_lv]; simp only [ls_eq, lv_shl, lv_add]
  refine lv_congr fun v => ?_
  have := ha v
  simp only [mem_lab]
  interval_cases h : a v <;> decide
theorem beat_iff {x th : ℕ} (h : Nat.sub (Nat.succ x) th ≠ 0) : th ≤ x := by
  change (x+1) - th ≠ 0 at h; omega
/-- the score of the interface, as a sum over the pairs -/
theorem lane_val {S : Score} {tb : ℕ → ℕ} {G : AdjTable} {a : Vertex → ℕ} (loop : ∀ i, G i i = false)
    (h : ∀ t l l2, S.ln t l l2 = ent (tb l2) (t * S.n + l)) : ∑ p, lane tb S.n G a p = S.val G a := by
  unfold Score.val; rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold lane
  by_cases ij : i = j
  · subst ij; simp [nonE, loop]
  · by_cases e : G i j = true
    · have n1 : (i, j) ∉ nonE G := by simp [nonE, e]
      have n2 : (i, j) ∈ dart G := by simpa using e
      rw [if_neg n1, if_pos n2, if_neg ij, if_pos e]
      exact sum_congr rfl fun v _ => (h _ _ _).symm
    · have n1 : (i, j) ∈ nonE G := by rw [mem_nonE]; exact ⟨ij, by simpa using e⟩
      rw [if_pos n1, if_neg ij, if_neg e]; exact (h _ _ _).symm
theorem low_bits (x r k : ℕ) : Nat.land (Nat.shiftRight x r) (Nat.sub (Nat.pow 2 k) 1) = (x >>> r) % 2^k := Nat.and_two_pow_sub_one_eq_mod _ _
theorem lnG_ent (tabs : List ℕ) (n t l l2 : ℕ) : T24.Price.lnG tabs n t l l2 = ent (T24.Price.nth tabs l2) (t * n + l) := by
  unfold T24.Price.lnG ent; rw [low_bits]; rfl
instance (tb : ℕ → ℕ) (n M : ℕ) : Decidable (Okt tb n M) := inferInstanceAs (Decidable (∀ l < n, _))
open T24 in
theorem okA : Okt (T24.Price.nth [tabA0, tabA1, tabA2, tabA3]) 4 (8*4) := by decide +kernel
open T24 in
theorem okB : Okt (T24.Price.nth [tabB0, tabB1, tabB2, tabB3]) 4 (8*4) := by decide +kernel
open T24 in
theorem okC : Okt (T24.Price.nth [tabC0, tabC1, tabC2, tabC3, tabC4, tabC5, tabC6]) 7 (11*7) := by decide +kernel

/-- all degrees are 4 to 7 -/
def D47 (G : AdjTable) : Prop := ∀ i, 4 ≤ dgr G i ∧ dgr G i ≤ 7
theorem D47.dg {G : AdjTable} (h : D47 G) : Dg G := fun i => .inr (h i)
theorem lab_deg {G : AdjTable} (h : D47 G) (l : ℕ) : lab (fun i => dgr G i - 4) l = dset G (l + 4) := by
  ext i; have := h i; rw [mem_lab, mem_dset]; omega
theorem nb_smat {G : AdjTable} (sym : ∀ i j, G i j = G j i) : nb G = mv fun p => smat 4 (fun i => dgr G i - 4) (cm G p) := by
  rw [nb_mv G sym]
  refine mv_congr fun p => sum_congr rfl fun v _ => ?_
  unfold cdt; rw [Nat.shiftLeft_eq, one_mul, mul_comm, pow_mul]; norm_num
/-- the test with labels given by the degrees -/
theorem beat4_sound {t0 t1 t2 t3 th : ℕ} (ok : Okt (T24.Price.nth [t0, t1, t2, t3]) 4 (8*4)) {G : AdjTable} (sym : ∀ i j, G i j = G j i)
    (dg : D47 G) (cG : Com23 G) (h : T24.beat4 t0 t1 t2 t3 th (word G) (dw G) (nb G) ≠ 0) :
    let S : Score := ⟨4, fun l => (0x7654 >>> (4 * l)) &&& 15, T24.Price.lnG [t0, t1, t2, t3] 4, th⟩
    ∃ a, S.Fits G a ∧ th ≤ S.val G a := by
  intro S
  have lt (i : Vertex) : dgr G i - 4 < 4 := by have := dg i; omega
  refine ⟨fun i => dgr G i - 4, fun i => ⟨lt i, ?_⟩, ?_⟩
  · have := dg i
    change (0x7654 >>> (4 * (dgr G i - 4))) &&& 15 = dgr G i
    obtain ⟨h1, h2⟩ := this
    interval_cases dgr G i <;> rfl
  · have k := beat_iff h
    rw [s4_dw dg.dg, s5_dw dg.dg, s6_dw dg.dg, s7_dw dg.dg, ← lab_deg dg 0, ← lab_deg dg 1, ← lab_deg dg 2, ← lab_deg dg 3, nb_smat sym,
      sc4_eq ok lt cG (by simp only [sum_range_succ, sum_range_zero, zero_add]; rw [add_assoc (_ + _)]; rfl)] at k
    rwa [lane_val (S := S) cG.loop fun t l l2 => lnG_ent _ _ _ _ _] at k
/-- the test with the seven labels of table C -/
theorem beat7_sound {G : AdjTable} (sym : ∀ i j, G i j = G j i) (dg : D47 G) (cG : Com23 G) {a b c : Finset Vertex}
    (ha : a ⊆ dset G 5) (hb : b ⊆ dset G 5) (hab : Disjoint a b) (hc : c ⊆ dset G 6)
    (h : T24.beat7 (word G) (dw G) (ls a) (ls b) (ls c) ≠ 0) : ∃ l, scoreC.Fits G l ∧ scoreC.th ≤ scoreC.val G l := by
  let l : Vertex → ℕ := fun i => if i ∈ a then 4 else if i ∈ b then 5 else if i ∈ c then 6 else dgr G i - 4
  have da {i} (h : i ∈ a) : dgr G i = 5 := mem_dset.mp (ha h)
  have db {i} (h : i ∈ b) : dgr G i = 5 := mem_dset.mp (hb h)
  have dc {i} (h : i ∈ c) : dgr G i = 6 := mem_dset.mp (hc h)
  have dab {i} (h : i ∈ a) : i ∉ b := disjoint_left.mp hab h
  have lt (i : Vertex) : l i < 7 := by have := dg i; simp only [l]; split_ifs <;> omega
  refine ⟨l, fun i => ⟨lt i, ?_⟩, ?_⟩
  · have := dg i
    change (0x6557654 >>> (4 * l i)) &&& 15 = dgr G i
    simp only [l]; split_ifs with h1 h2 h3
    · rw [da h1]; rfl
    · rw [db h2]; rfl
    · rw [dc h3]; rfl
    · obtain ⟨h1, h2⟩ := this
      interval_cases dgr G i <;> rfl
  · have k := beat_iff h
    have L0 : dset G 4 = lab l 0 := by
      ext i; have := dg i; simp only [mem_dset, mem_lab, l]; split_ifs with h1 h2 h3
      · simp [da h1]
      · simp [db h2]
      · simp [dc h3]
      · omega
    have L1 : (dset G 5 \ a) \ b = lab l 1 := by
      ext i; have := dg i; simp only [mem_sdiff, mem_dset, mem_lab, l]; split_ifs with h1 h2 h3
      · simp [h1]
      · simp [h2]
      · simp [dc h3]
      · simp only [h1, h2, not_false_eq_true, and_true]; omega
    have L2 : dset G 6 \ c = lab l 2 := by
      ext i; have := dg i; simp only [mem_sdiff, mem_dset, mem_lab, l]; split_ifs with h1 h2 h3
      · simp [da h1]
      · simp [db h2]
      · simp [h3]
      · simp only [h3, not_false_eq_true, and_true]; omega
    have L3 : dset G 7 = lab l 3 := by
      ext i; have := dg i; simp only [mem_dset, mem_lab, l]; split_ifs with h1 h2 h3
      · simp [da h1]
      · simp [db h2]
      · simp [dc h3]
      · omega
    have L4 : a = lab l 4 := by
      ext i; have := dg i; simp only [mem_lab, l]; split_ifs with h1 h2 h3 <;> simp only [h1, true_iff, false_iff] <;> omega
    have L5 : b = lab l 5 := by
      ext i; have := dg i; simp only [mem_lab, l]; split_ifs with h1 h2 h3
      · simp [dab h1]
      · simp [h2]
      · simp [h2]
      · simp only [h2, false_iff]; omega
    have L6 : c = lab l 6 := by
      ext i; have := dg i; simp only [mem_lab, l]; split_ifs with h1 h2 h3
      · exact iff_of_false (fun h => by have := da h1; have := dc h; omega) (by norm_num)
      · exact iff_of_false (fun h => by have := db h2; have := dc h; omega) (by norm_num)
      · simp [h3]
      · simp only [h3, false_iff]; omega
    have bs : b ⊆ dset G 5 \ a := fun i h => mem_sdiff.mpr ⟨hb h, fun h' => dab h' h⟩
    change T24.thC ≤ T24.sc7 (T24.s4 (dw G)) ((T24.s5 (dw G) - ls a) - ls b) (T24.s6 (dw G) - ls c) (T24.s7 (dw G)) (ls a) (ls b) (ls c) (word G) at k
    rw [s4_dw dg.dg, s5_dw dg.dg, s6_dw dg.dg, s7_dw dg.dg, ls_sub ha, ls_sub bs, ls_sub hc, L0, L1, L2, L3, L4, L5, L6] at k
    change T24.thC ≤ T24.sc7a _ _ _ _ _ _ _ _ (T24.nbrX _ (T24.codes7 _ _ _ _ _ _ _)) _ _ at k
    rw [codes_lv lt, nbrX_word G sym (fun v => by
        have : 4^(l v) ≤ 4^6 := Nat.pow_le_pow_right (by norm_num) (by have := lt v; omega)
        omega)] at k
    refine k.trans (le_of_eq ((sc7a_eq okC lt cG ?_).trans (lane_val (S := scoreC) cG.loop fun t l l2 => lnG_ent _ _ _ _ _)))
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change ((ls _ * _ + ls _ * _) + ((ls _ * _ + ls _ * _) + (ls _ * _ + (ls _ * _ + ls _ * _)))) = _
    simp only [add_assoc]; rfl
end P24.Walk
