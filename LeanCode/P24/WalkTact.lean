import P24.WalkEvid
/-! # Evidence II: exclusion, larger keys -/
namespace P24.Walk
open Finset Hull24

/-- the two pairs of opposite neighbours of a vertex of degree 4 -/
structure Opp4 (T : AdjTable) (y a b c d : Vertex) : Prop where
  hood_eq : hood T y = {a, b, c, d}
  ab : a ≠ b
  cd : c ≠ d
  nab : T a b = false
  ncd : T c d = false
theorem dpat_eq {T : AdjTable} (m : Mesh T) (dg : ∀ i, dgr T i ≤ 7) {y : Vertex} (hy : dgr T y = 4) (s : ℕ) :
    ∃ a b c d, Opp4 T y a b c d ∧ T24.dpat (word T) (dw T) y.val s = 6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d) := by
  have ne : (hood T y).Nonempty := card_pos.mp (by unfold dgr at hy; omega)
  obtain ⟨i, hi, i1, i2⟩ := ix_low ne
  have yi : T y i = true := by simpa using hi
  have c2 := m.adj _ _ yi
  obtain ⟨j, hj, j1, j2⟩ := ix_low (r := hood T y ∩ hood T i) (card_pos.mp (by omega))
  obtain ⟨p, q, pq, e⟩ := card_eq_two.mp c2
  obtain ⟨l, jl, e⟩ : ∃ l, j ≠ l ∧ hood T y ∩ hood T i = {j, l} := by
    rw [e] at hj
    rcases (by simpa using hj : j = p ∨ j = q) with rfl | rfl
    · exact ⟨q, pq, e⟩
    · exact ⟨p, pq.symm, by rw [e, pair_comm]⟩
  have hj := mem_inter.mp (e ▸ mem_insert_self j {l})
  have hl := mem_inter.mp (e ▸ mem_insert_of_mem (mem_singleton_self l) : l ∈ hood T y ∩ hood T i)
  have ii : i ∉ hood T i := by simp [m.loop]
  have c1 : ((hood T y \ (hood T y ∩ hood T i)) \ {i}).card = 1 := by
    rw [card_sdiff_of_subset (by simp [hi, ii]), card_sdiff_of_subset inter_subset_left, c2, card_singleton]; unfold dgr at hy; omega
  obtain ⟨k, hk⟩ := card_eq_one.mp c1
  have k1 := mem_sdiff.mp (hk ▸ mem_singleton_self k : k ∈ (hood T y \ (hood T y ∩ hood T i)) \ {i})
  have k2 := mem_sdiff.mp k1.1
  have ki : k ≠ i := by simpa using k1.2
  have kn : T i k = false := by
    by_contra c; exact k2.2 (mem_inter.mpr ⟨k2.1, by simpa using c⟩)
  have jln : T j l = false := by
    by_contra c
    have := m.hood_free y i hi j hj.1 l hl.1 (by simpa using hj.2) (by simpa using c)
    rw [m.sym, show T i l = true by simpa using hl.2] at this; exact Bool.noConfusion this
  have he : hood T y = {i, k, j, l} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hi
      · exact k2.1
      · exact hj.1
      · exact hl.1
    · have a1 : j ≠ i := fun h => by rw [h] at hj; exact ii hj.2
      have a2 : l ≠ i := fun h => by rw [h] at hl; exact ii hl.2
      have a3 : k ≠ j := fun h => k2.2 (h ▸ mem_inter.mpr hj)
      have a4 : k ≠ l := fun h => k2.2 (h ▸ mem_inter.mpr hl)
      rw [show (hood T y).card = 4 from hy, card_insert_of_notMem (by simp [ki.symm, a1.symm, a2.symm]), card_insert_of_notMem (by simp [a3, a4]), card_pair jl]
  have v : T24.dpat (word T) (dw T) y.val s = T24.ifz s (T24.prd (dgr T i) (dgr T k) * 6 + T24.prd (dgr T j) (dgr T l)) (T24.prd (dgr T j) (dgr T l) * 6 + T24.prd (dgr T i) (dgr T k)) := by
    unfold T24.dpat T24.dpat0
    rw [dg_dw T dg, hy, show Nat.xor 4 4 = 0 from xor_zero_iff.mpr rfl, ifz_zero, row_word, i1, row_word]
    change T24.dpat1 (dw T) (wd (hood T y)) i.val (wd (hood T y) &&& wd (hood T i)) s = _
    rw [wd_and]
    change T24.ifz s (T24.pr (dw T) i.val (T24.ix (wd (hood T y) - wd (hood T y ∩ hood T i) - 1 <<< i.val)) * 6 + T24.pr (dw T) (T24.ix (T24.low (wd (hood T y ∩ hood T i)))) (T24.ix (wd (hood T y ∩ hood T i) - T24.low (wd (hood T y ∩ hood T i)))))
      (T24.pr (dw T) (T24.ix (T24.low (wd (hood T y ∩ hood T i)))) (T24.ix (wd (hood T y ∩ hood T i) - T24.low (wd (hood T y ∩ hood T i)))) * 6 + T24.pr (dw T) i.val (T24.ix (wd (hood T y) - wd (hood T y ∩ hood T i) - 1 <<< i.val))) = _
    rw [one_shl, wd_sub inter_subset_left, wd_sub (by simp [hi, ii]), hk, ix_single, j1, j2, e, wd_sub (by simp), pair_sdiff jl, ix_single, pr_word, pr_word]
  rw [v, ifz_ite]
  split_ifs
  · exact ⟨i, k, j, l, ⟨he, ki.symm, jl, kn, jln⟩, by ring⟩
  · refine ⟨j, l, i, k, ⟨?_, jl, ki.symm, jln, kn⟩, by ring⟩
    rw [he]; ext x; simp only [mem_insert, mem_singleton]; tauto

section
variable {T : AdjTable} (m : Mesh T) (dg : ∀ i, dgr T i ≤ 7)
include m dg
theorem dpat_red {M y s : ℕ} (hM : M < 2^48) (h : T24.has M (T24.dpat (word T) (dw T) y s) ≠ 0) :
    Red T (T24.dpat (word T) (dw T) y s) (T24.kS (word T) (dw T) y) (T24.kT (word T) (dw T) y) := by
  have lt := has_lt hM h
  have y4 : T24.dg (dw T) y = 4 := by
    by_contra k
    apply absurd lt; unfold T24.dpat; rw [ifz_pos (fun e => k (xor_zero_iff.mp e))]; norm_num
  have hy : y < 24 := by by_contra k; rw [dg_big T (not_lt.mp k)] at y4; norm_num at y4
  obtain ⟨a, b, c, d, o, e⟩ := dpat_eq m dg (y := ⟨y, hy⟩) (by rw [← dg_dw T dg]; exact y4) s
  refine .inl ⟨⟨y, hy⟩, a, b, c, d, o.hood_eq, by rw [← dg_dw T dg]; exact y4, o.ab, o.cd, o.nab, o.ncd, e, kS_word T dg ⟨y, hy⟩, kT_word T ⟨y, hy⟩⟩
theorem epat_red {M y z : ℕ} (hM : M < 2^48) (h : T24.has M (T24.epat (word T) (dw T) y z) ≠ 0) :
    Red T (T24.epat (word T) (dw T) y z) (T24.kS (word T) (dw T) y + T24.kS (word T) (dw T) z) (T24.kT (word T) (dw T) y + T24.kT (word T) (dw T) z) := by
  have lt := has_lt hM h
  have b : (T24.row (word T) y >>> z) &&& 1 ≠ 0 := by
    intro k
    apply absurd lt; change ¬T24.ifz ((T24.row (word T) y >>> z) &&& 1) 99 _ < 48; rw [k, ifz_zero]; norm_num
  obtain ⟨y, z, rfl, rfl, e⟩ := row_bit_vertex b
  obtain ⟨a, c, ac, com⟩ := card_eq_two.mp (m.adj _ _ e)
  have code : (dgr T y = 5 ∧ dgr T z = 5) ∨ (dgr T y = 7 ∧ dgr T z = 7) := by
    by_contra k
    apply absurd lt
    have v : T24.epat (word T) (dw T) y.val z.val = T24.epat1 (dw T) (T24.row (word T) y.val &&& T24.row (word T) z.val) ((dgr T y <<< 3) + dgr T z) := by
      rw [← dg_dw T dg, ← dg_dw T dg]
      change T24.ifz ((T24.row (word T) y.val >>> z.val) &&& 1) 99 _ = _
      rw [ifz_pos b]; rfl
    have hy := dg y; have hz := dg z
    rw [v]; unfold T24.epat1
    rw [ifz_pos (fun h => k (.inl (by have := xor_zero_iff.mp h; rw [Nat.shiftLeft_eq] at this; omega))),
      ifz_pos (fun h => k (.inr (by have := xor_zero_iff.mp h; rw [Nat.shiftLeft_eq] at this; omega)))]; norm_num
  rw [kS_word T dg, kS_word T dg, kT_word, kT_word]
  rcases code with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · exact .inr (.inl ⟨y, z, a, c, e, hy, hz, ac, com, epat_five dg e hy hz ac com, rfl, rfl⟩)
  · have v := epat_seven dg e hy hz ac com
    have k : ((dgr T a - 5) + (dgr T c - 5)) + ((4 - dgr T a) + (4 - dgr T c)) = 0 := by
      by_contra k; rw [v, fpat_eq, ifz_pos k] at lt; norm_num at lt
    refine .inr (.inr ⟨y, z, a, c, e, hy, hz, ac, com, by omega, by omega, ?_, rfl, rfl⟩)
    rw [v, fpat_eq, k, ifz_zero]
    split_ifs <;> omega
theorem red_bounds {q s t : ℕ} (h : Red T q s t) : s < 2^20 ∧ t < 2^24 := by
  have a (i : Vertex) := r1_lt T i dg
  have b (i : Vertex) := r2_lt T i (dg i)
  rcases h with ⟨y, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨y, z, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨y, z, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · have := a y; have := b y; constructor <;> omega
  · have := a y; have := b y; have := a z; have := b z; constructor <;> omega
  · have := a y; have := b y; have := a z; have := b z; constructor <;> omega
end
theorem lvl_key {k p s1 t1 q s t : ℕ} (h : T24.lvl k p s1 t1 - T24.lvl k q s t ≠ 0) (b : s < 2^20) (c : t < 2^24) : key q s t < key p s1 t1 := by
  unfold key
  rcases k with _ | _ | k
  · change (47 - p) - (47 - q) ≠ 0 at h; omega
  · change (((47 - p) <<< 20) + s1) - (((47 - q) <<< 20) + s) ≠ 0 at h
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h; omega
  · change ((((((47 - p) <<< 20) + s1) <<< 24) + t1)) - ((((((47 - q) <<< 20) + s) <<< 24) + t)) ≠ 0 at h
    simp only [Nat.shiftLeft_eq] at h; omega
/-- a reduction in the set `M` with a larger key than `(q, s, t)` -/
def Larger (T : AdjTable) (M q s t : ℕ) : Prop := ∃ q' s' t', Red T q' s' t' ∧ T24.has M q' ≠ 0 ∧ key q s t < key q' s' t'
theorem up_sound {T : AdjTable} {M k p s1 t1 q s t H : ℕ} (h : T24.up M k p s1 t1 q s t H ≠ 0) (b : s < 2^20) (c : t < 2^24)
    (r : T24.has M p ≠ 0 → Red T p s1 t1) : Larger T M q s t := by
  obtain ⟨h1, h2⟩ := ifz_ne' h
  exact ⟨p, s1, t1, r h1, h1, lvl_key (ifz_ne' h2).1 b c⟩

/-! ### Exclusion -/
/-- isomorphic to a stored graph -/
def Stored (T : AdjTable) : Prop := ∃ i < 33530, Same T (tabOf (T24.keyAt i))
section
variable {T : AdjTable} (A : Adm T) (B : BelowABC T) (C : Com23 T)
theorem _root_.P24.Adm.d47 (A : Adm T) : D47 T := fun i => ⟨A.low i, A.high i⟩
include A
theorem inad_false {i j p q : ℕ} : T24.inad (word T) (dw T) i j p q = 0 := by
  by_contra h
  have dgr7 : ∀ i, dgr T i ≤ 7 := A.high
  have ra (i j : Vertex) : T24.row (word T) i.val &&& T24.row (word T) j.val = wd (hood T i ∩ hood T j) := by rw [row_word, row_word, wd_and]
  by_cases e : (T24.row (word T) i >>> j) &&& 1 = 0
  · -- a 4-cycle
    have h : T24.cyc (word T) (dw T) (T24.row (word T) i &&& T24.row (word T) j) i j p q ≠ 0 := by
      change T24.ifz ((T24.row (word T) i >>> j) &&& 1) _ _ ≠ 0 at h; rwa [e, ifz_zero] at h
    unfold T24.cyc at h
    obtain ⟨ij, h⟩ := ifz_ne' h
    obtain ⟨pq, h⟩ := ifz_ne' h
    obtain ⟨cp, h⟩ := ifz_ne' h
    obtain ⟨cq, h⟩ := ifz_ne' h
    obtain ⟨npq, h⟩ := ifz_ne h
    have non : (((T24.row (word T) i &&& T24.row (word T) j) &&& T24.row (word T) p) &&& T24.row (word T) q) &&& T24.msk (T24.s4 (dw T)) = 0 := (ifz_ne h).1
    have hi : i < 24 := by
      by_contra k; apply cp; change ((T24.row (word T) i &&& T24.row (word T) j) >>> p) &&& 1 = 0
      rw [row_big T (not_lt.mp k), Nat.zero_and, Nat.zero_shiftRight, Nat.zero_and]
    have hj : j < 24 := by
      by_contra k; apply cp; change ((T24.row (word T) i &&& T24.row (word T) j) >>> p) &&& 1 = 0
      rw [row_big T (not_lt.mp k), Nat.and_zero, Nat.zero_shiftRight, Nat.zero_and]
    have clt : T24.row (word T) i &&& T24.row (word T) j < 2^24 := Nat.and_lt_two_pow _ (row_lt T j)
    have hp : p < 24 := by by_contra k; exact cp (bit_big clt (not_lt.mp k))
    have hq : q < 24 := by by_contra k; exact cq (bit_big clt (not_lt.mp k))
    lift i to Vertex using hi; lift j to Vertex using hj; lift p to Vertex using hp; lift q to Vertex using hq
    have cp : ((T24.row (word T) i.val &&& T24.row (word T) j.val) >>> p.val) &&& 1 ≠ 0 := cp
    have cq : ((T24.row (word T) i.val &&& T24.row (word T) j.val) >>> q.val) &&& 1 ≠ 0 := cq
    have npq : (T24.row (word T) p.val >>> q.val) &&& 1 = 0 := npq
    rw [ra, bit_and_one] at cp cq; rw [bit_row] at npq e
    have mp : p ∈ hood T i ∩ hood T j := by by_contra k; rw [if_neg k] at cp; exact cp rfl
    have mq : q ∈ hood T i ∩ hood T j := by by_contra k; rw [if_neg k] at cq; exact cq rfl
    have fpq : T p q = false := by by_contra k; rw [if_pos (by simpa using k)] at npq; exact one_ne_zero npq
    have fij : T i j = false := by by_contra k; rw [if_pos (by simpa using k)] at e; exact one_ne_zero e
    simp only [mem_inter, hood_mem] at mp mq
    have sym := A.mesh.sym
    obtain ⟨v, hv⟩ := A.square i p j q (fun h => ij (xor_zero_iff.mpr (by rw [h]))) (fun h => pq (xor_zero_iff.mpr (by rw [h])))
      mp.1 (by rw [sym]; exact mp.2) mq.2 (by rw [sym]; exact mq.1) fij fpq
    have v4 : dgr T v = 4 := by
      have a1 : i ≠ p := fun h => by rw [h, A.mesh.loop] at mp; exact Bool.noConfusion mp.1
      have a2 : i ≠ q := fun h => by rw [h, A.mesh.loop] at mq; exact Bool.noConfusion mq.1
      have a3 : j ≠ p := fun h => by rw [h, A.mesh.loop] at mp; exact Bool.noConfusion mp.2
      have a4 : j ≠ q := fun h => by rw [h, A.mesh.loop] at mq; exact Bool.noConfusion mq.2
      have a5 : i ≠ j := fun h => ij (xor_zero_iff.mpr (by rw [h]))
      have a6 : p ≠ q := fun h => pq (xor_zero_iff.mpr (by rw [h]))
      unfold dgr; rw [hv, card_insert_of_notMem (by simp [a1, a2, a5]), card_insert_of_notMem (by simp [a3.symm, a6]), card_pair a4]
    rw [s4_dw A.d47.dg, msk_ls, ra, row_word, row_word, wd_and, wd_and, wd_and, wd_zero] at non
    have : v ∈ hood T i ∩ hood T j ∩ hood T p ∩ hood T q ∩ dset T 4 := by
      have k (x : Vertex) (hx : x ∈ hood T v) : v ∈ hood T x := by simp only [hood_mem] at hx ⊢; rw [sym]; exact hx
      simp only [mem_inter, mem_dset]
      exact ⟨⟨⟨⟨k i (by rw [hv]; simp), k j (by rw [hv]; simp)⟩, k p (by rw [hv]; simp)⟩, k q (by rw [hv]; simp)⟩, v4⟩
    rw [non] at this; simp at this
  · obtain ⟨i, j, rfl, rfl, ij⟩ := row_bit_vertex e
    change T24.ifz ((T24.row (word T) i.val >>> j.val) &&& 1) _ (T24.ifz (Nat.xor (T24.dg (dw T) i.val) 4 + Nat.xor (T24.dg (dw T) j.val) 4) 1 0) ≠ 0 at h
    rw [ifz_pos e] at h
    have k : Nat.xor (T24.dg (dw T) i.val) 4 + Nat.xor (T24.dg (dw T) j.val) 4 = 0 := by
      by_contra k; rw [ifz_pos k] at h; exact h rfl
    have k1 := xor_zero_iff.mp (Nat.add_eq_zero_iff.mp k).1
    have k2 := xor_zero_iff.mp (Nat.add_eq_zero_iff.mp k).2
    rw [dg_dw T dgr7] at k1 k2
    exact A.four i j ij k1 k2
theorem e4_sound {H : ℕ} (h : T24.e4 T24.keyAt (word T) H ≠ 0) : Stored T := by
  have k := (ifz_ne' h).1
  set j := Nat.land H 65535
  obtain ⟨K, s1, s2, s3, s4⟩ := key_graph j
  rw [s3] at k
  obtain ⟨_, σ, _, e⟩ := iso_sound le_rfl s1 A.mesh.sym (fun i hi => absurd i.isLt (not_lt.mpr hi)) k
  refine ⟨j, ?_, ?_⟩
  · by_contra c
    have z : T24.keyAt j = 0 := (T24.keys_table j).1.mpr (not_lt.mp c)
    have h0 := bel_word (G := K) (by rw [← s3, z]) 0
    have := A.low (σ 0)
    have e2 : hood K 0 = hood (rel σ T) 0 := by ext x; simp [rel, e]
    rw [e2, hood_rel, map_eq_empty] at h0
    unfold deg at this; rw [h0] at this; simp at this
  · rw [s4]; exact Same.symm ⟨σ, e⟩
include C in
theorem e2_sound {H : ℕ} (h : T24.e2 (word T) (dw T) H ≠ 0) : ∃ l, scoreC.Fits T l ∧ scoreC.th ≤ scoreC.val T l := by
  obtain ⟨a, ha⟩ := mask24 H
  obtain ⟨b, hb⟩ := mask24 (H >>> 24)
  obtain ⟨c, hc⟩ := mask24 (H >>> 48)
  have h : T24.by7 (word T) (dw T) H (T24.spr (H &&& 16777215) &&& T24.s5 (dw T)) (T24.spr ((H >>> 24) &&& 16777215) &&& T24.s5 (dw T))
    (T24.spr ((H >>> 48) &&& 16777215) &&& T24.s6 (dw T)) ≠ 0 := h
  rw [ha, hb, hc, spr_wd, spr_wd, spr_wd, s5_dw A.d47.dg, s6_dw A.d47.dg, ls_and, ls_and, ls_and] at h
  have k := (ifz_ne' h).1
  change T24.beat7 (word T) (dw T) (ls (a ∩ dset T 5)) (ls (b ∩ dset T 5) - (ls (b ∩ dset T 5) &&& ls (a ∩ dset T 5))) (ls (c ∩ dset T 6)) ≠ 0 at k
  rw [ls_and, ls_sub inter_subset_left] at k
  refine beat7_sound A.mesh.sym A.d47 C inter_subset_right (sdiff_subset.trans inter_subset_right) ?_ inter_subset_right k
  rw [disjoint_left]; intro x hx hy
  have := (mem_sdiff.mp hy)
  exact this.2 (mem_inter.mpr ⟨this.1, hx⟩)
include B C
/-- the first five kinds of evidence -/
theorem ev_sound {H : ℕ} (h : T24.e0 (word T) (dw T) (nb T) H ≠ 0 ∨ T24.e1 (word T) (dw T) (nb T) H ≠ 0 ∨ T24.e2 (word T) (dw T) H ≠ 0 ∨
    T24.e3 (word T) (dw T) H ≠ 0 ∨ T24.e4 T24.keyAt (word T) H ≠ 0) : Stored T := by
  rcases h with h | h | h | h | h
  · obtain ⟨a, h1, h2⟩ := beat4_sound okA A.mesh.sym A.d47 C (ifz_ne' h).1
    exact absurd (B scoreA (.inl rfl) a h1) (not_lt.mpr h2)
  · obtain ⟨a, h1, h2⟩ := beat4_sound okB A.mesh.sym A.d47 C (ifz_ne' h).1
    exact absurd (B scoreB (.inr (.inl rfl)) a h1) (not_lt.mpr h2)
  · obtain ⟨a, h1, h2⟩ := e2_sound A C h
    exact absurd (B scoreC (.inr (.inr rfl)) a h1) (not_lt.mpr h2)
  · exact absurd (inad_false A) (ifz_ne' h).1
  · exact e4_sound A h
theorem excl_sound {H : ℕ} (h : T24.excl T24.keyAt (word T) (dw T) (nb T) H ≠ 0) : Stored T := by
  rcases sw_cases h with h | h | h | h | h | h | h | h
  · exact ev_sound A B C (.inl h)
  · exact ev_sound A B C (.inr (.inl h))
  · exact ev_sound A B C (.inr (.inr (.inl h)))
  · exact ev_sound A B C (.inr (.inr (.inr (.inl h))))
  · exact ev_sound A B C (.inr (.inr (.inr (.inr h))))
  all_goals exact absurd rfl h
theorem tact_sound {M q s t H : ℕ} (hM : M < 2^48) (hq : T24.has M q ≠ 0) (b : s < 2^20) (c : t < 2^24)
    (h : T24.tact T24.keyAt M q s t (word T) (dw T) (nb T) H ≠ 0) : Stored T ∨ Larger T M q s t := by
  have m := A.mesh
  have dg : ∀ i, dgr T i ≤ 7 := A.high
  unfold T24.tact at h; rw [ifz_pos hq] at h
  rcases sw_cases h with h | h | h | h | h | h | h | h
  · exact .inl (ev_sound A B C (.inl h))
  · exact .inl (ev_sound A B C (.inr (.inl h)))
  · exact .inl (ev_sound A B C (.inr (.inr (.inl h))))
  · exact .inl (ev_sound A B C (.inr (.inr (.inr (.inl h)))))
  · exact .inl (ev_sound A B C (.inr (.inr (.inr (.inr h)))))
  · exact .inr (up_sound h b c (dpat_red m dg hM))
  · exact .inr (up_sound h b c (dpat_red m dg hM))
  · exact .inr (up_sound h b c (epat_red m dg hM))
end
end P24.Walk
