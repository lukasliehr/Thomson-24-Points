import P24.WalkTact
import P24.WalkState
/-! # Rejections: a standard reduction with a larger rank -/
namespace P24.Walk
open Finset Hull24

/-! ### Ranks as single numbers -/
/-- rank of a vertex of degree 4 -/
def rkV (T : AdjTable) (v : Vertex) : ℕ := (r1 T v * 2^24 + r2 T v) * 2^50 + r3 T v
/-- rank of the new edge of a deletion -/
def rkD (T : AdjTable) (a b : Vertex) : ℕ := (dgr T a + dgr T b) * 2^40 + ((r1 T a + r1 T b) * 2^24 + (r2 T a + r2 T b))
/-- rank of a contraction -/
def rkC (T : AdjTable) (y z : Vertex) : ℕ := (r1 T y + r1 T z) * 2^24 + (r2 T y + r2 T z)
theorem lex {x y a b B : ℕ} (h : x < y) (ha : a < B) : x * B + a < y * B + b := by
  calc x * B + a < x * B + B := Nat.add_lt_add_left ha _
    _ = (x + 1) * B := by ring
    _ ≤ y * B := Nat.mul_le_mul_right _ h
    _ ≤ y * B + b := Nat.le_add_right _ _
theorem lex2 {y1 x1 z1 y2 x2 z2 A B : ℕ} (h : y1 * (A * B) + x1 * B < y2 * (A * B) + x2 * B) (hz : z1 < B) :
    y1 * (A * B) + (x1 * B + z1) < y2 * (A * B) + (x2 * B + z2) := by
  have e (y x : ℕ) : y * (A * B) + x * B = (y * A + x) * B := by ring
  rw [e, e] at h
  rw [← add_assoc, ← add_assoc, e, e]; exact lex (lt_of_mul_lt_mul_right h (Nat.zero_le _)) hz
theorem gt_sound {x y H : ℕ} (h : T24.gt x y H ≠ 0) : x < y := by
  have := (ifz_ne' h).1
  change y - x ≠ 0 at this; omega
/-- the vertex of a number that is not trivial in a table -/
theorem dg_vertex {T : AdjTable} (dg : ∀ i, dgr T i ≤ 7) {v d : ℕ} (hd : 0 < d) (h : T24.dg (dw T) v = d) : ∃ v' : Vertex, v = v'.val ∧ dgr T v' = d := by
  have hv : v < 24 := by by_contra k; rw [dg_big T (not_lt.mp k)] at h; omega
  exact ⟨⟨v, hv⟩, rfl, by rw [← dg_dw T dg]; exact h⟩
theorem shl_add (x z c : ℕ) : Nat.add (Nat.shiftLeft x c) z = x * 2^c + z := by
  change x <<< c + z = _; rw [Nat.shiftLeft_eq]
theorem kST_eq (A D v : ℕ) : T24.kST A D v = T24.kS A D v * 2^24 + T24.kT A D v := shl_add _ _ _
theorem kSTV_eq (A D v : ℕ) : T24.kSTV A D v = (T24.kS A D v * 2^24 + T24.kT A D v) * 2^50 + T24.kV A D v := by
  rw [← kST_eq]; exact shl_add _ _ _
theorem dkey0 (A D a b : ℕ) : T24.dkey 0 A D a b = T24.dg D a + T24.dg D b := rfl
theorem dkey1 (A D a b : ℕ) : T24.dkey 1 A D a b = (T24.dg D a + T24.dg D b) * 2^40 + ((T24.kS A D a + T24.kS A D b) * 2^24 + 0) := by
  unfold T24.dkey
  rw [ifz_pos (x := 1) one_ne_zero, show Nat.pred 1 = 0 from rfl, ifz_zero, shl_add, shl_add]; rfl
theorem dkey2 (k A D a b : ℕ) : T24.dkey (k+2) A D a b = (T24.dg D a + T24.dg D b) * 2^40 + ((T24.kS A D a + T24.kS A D b) * 2^24 + (T24.kT A D a + T24.kT A D b)) := by
  unfold T24.dkey
  rw [ifz_pos (x := k+2) (Nat.succ_ne_zero _), show Nat.pred (k+2) = k+1 from rfl, ifz_pos (x := k+1) (Nat.succ_ne_zero _), shl_add, shl_add]; rfl
theorem ekey0 (A D a b : ℕ) : T24.ekey 0 A D a b = (T24.kS A D a + T24.kS A D b) * 2^24 + 0 := by
  unfold T24.ekey; rw [ifz_zero, shl_add]; rfl
theorem ekey1 (k A D a b : ℕ) : T24.ekey (k+1) A D a b = (T24.kS A D a + T24.kS A D b) * 2^24 + (T24.kT A D a + T24.kT A D b) := by
  unfold T24.ekey; rw [ifz_pos (x := k+1) (Nat.succ_ne_zero _), shl_add]; rfl
section
variable {T : AdjTable} (dg : ∀ i, dgr T i ≤ 7)
include dg
theorem rjv_sound {f : ℕ → ℕ → ℕ → ℕ} {n : Vertex} {v H : ℕ} (hf : f = T24.kS ∨ f = T24.kST ∨ f = T24.kSTV)
    (h : T24.rjv f (word T) (dw T) n.val v H ≠ 0) : ∃ v' : Vertex, dgr T v' = 4 ∧ rkV T n < rkV T v' := by
  obtain ⟨h1, h2⟩ := ifz_ne h
  obtain ⟨v, rfl, v4⟩ := dg_vertex dg (by norm_num) (xor_zero_iff.mp h1)
  refine ⟨v, v4, ?_⟩
  have lt := gt_sound h2
  have a1 := r2_lt T n (dg n); have a2 := r2_lt T v (dg v); have b1 := r3_lt T n dg; have b2 := r3_lt T v dg
  unfold rkV
  rcases hf with rfl | rfl | rfl
  · rw [kS_word T dg, kS_word T dg] at lt; exact lex (lex lt (a1.trans_lt (by norm_num))) b1
  · rw [kST_eq, kST_eq, kS_word T dg, kS_word T dg, kT_word, kT_word] at lt; exact lex lt b1
  · rw [kSTV_eq, kSTV_eq, kS_word T dg, kS_word T dg, kT_word, kT_word, kV_word T n (by have := dg n; omega), kV_word T v (by have := dg v; omega)] at lt; exact lt
theorem dkey_lt {k : ℕ} {a b c d : Vertex} (h : T24.dkey k (word T) (dw T) a.val b.val < T24.dkey k (word T) (dw T) c.val d.val) : rkD T a b < rkD T c d := by
  have B (i : Vertex) := r1_lt T i dg
  have C (i : Vertex) := r2_lt T i (dg i)
  have a1 := B a; have a2 := B b; have a3 := B c; have a4 := B d; have b1 := C a; have b2 := C b; have b3 := C c; have b4 := C d
  have e0 (a b : Vertex) : T24.dkey 0 (word T) (dw T) a.val b.val = dgr T a + dgr T b := by
    rw [dkey0, dg_dw T dg, dg_dw T dg]
  have e1 (a b : Vertex) : T24.dkey 1 (word T) (dw T) a.val b.val = (dgr T a + dgr T b) * 2^40 + (r1 T a + r1 T b) * 2^24 := by
    rw [dkey1, dg_dw T dg, dg_dw T dg, kS_word T dg, kS_word T dg, add_zero]
  have e2 (k : ℕ) (a b : Vertex) : T24.dkey (k+2) (word T) (dw T) a.val b.val = rkD T a b := by
    rw [dkey2, dg_dw T dg, dg_dw T dg, kS_word T dg, kS_word T dg, kT_word, kT_word]; rfl
  rcases k with _ | _ | k
  · rw [e0, e0] at h
    have b : (r1 T a + r1 T b) * 2^24 + (r2 T a + r2 T b) < 2^40 := by
      generalize r1 T a = x1 at *; generalize r1 T b = x2 at *; generalize r2 T a = x3 at *; generalize r2 T b = x4 at *; omega
    exact lex h b
  · rw [e1, e1] at h
    unfold rkD
    have bb : r2 T a + r2 T b < 2^24 := by omega
    rw [show 2^40 = 2^16 * 2^24 by norm_num] at h ⊢; exact lex2 h bb
  · rw [e2, e2] at h; exact h
theorem rjd_sound {k H : ℕ} {n a b c d : Vertex} (ab : a ≠ b) (an : a ≠ n) (bn : b ≠ n) (h : T24.rjd k (word T) (dw T) n.val a.val b.val c.val d.val H ≠ 0) :
    hood T c ∩ hood T d = {a, b, n} ∧ rkD T a b < rkD T c d := by
  obtain ⟨h1, h2⟩ := ifz_ne h
  have h1 : T24.row (word T) c.val &&& T24.row (word T) d.val = (1 <<< a.val + 1 <<< b.val) + 1 <<< n.val := xor_zero_iff.mp h1
  rw [row_word, row_word, wd_and, two_shl ab, one_shl, wd_add (by simp [an.symm, bn.symm]), wd_inj] at h1
  refine ⟨by rw [h1]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto, dkey_lt dg (gt_sound (ifz_ne' h2).2)⟩
theorem ctr_sound {y z : ℕ} (m : Mesh T) (h : T24.ctr (word T) (dw T) y z ≠ 0) : ∃ y' z' : Vertex, y = y'.val ∧ z = z'.val ∧ dgr T y' = 5 ∧ dgr T z' = 5 ∧ Mesh.Good T y' z' := by
  obtain ⟨h1, h2⟩ := ifz_ne' h
  obtain ⟨y, z, rfl, rfl, e⟩ := row_bit_vertex h1
  obtain ⟨h3, h4⟩ := ifz_ne h2
  have h3 := xor_zero_iff.mp h3
  have c : dgr T y = 5 ∧ dgr T z = 5 := by
    have h3 : (T24.dg (dw T) y.val <<< 3) + T24.dg (dw T) z.val = 45 := h3
    rw [dg_dw T dg, dg_dw T dg, Nat.shiftLeft_eq] at h3
    have := dg y; have := dg z; omega
  refine ⟨y, z, rfl, rfl, c.1, c.2, e, ?_⟩
  have com := m.adj _ _ e
  have yz : z ∈ hood T y := by simpa using e
  have zy : y ∈ hood T z := by simpa using (m.sym z y).trans e
  have yy : y ∉ hood T y := by simp [m.loop]
  have zz : z ∉ hood T z := by simp [m.loop]
  -- the other neighbours
  set X := hood T y \ insert z (hood T y ∩ hood T z) with hX
  set Y := hood T z \ insert y (hood T y ∩ hood T z) with hY
  have eX : T24.row (word T) y.val - ((T24.row (word T) y.val &&& T24.row (word T) z.val) + 1 <<< z.val) = wd X := by
    rw [row_word, row_word, wd_and, one_shl, wd_add (by simp [zz]), wd_sub (union_subset inter_subset_left (by simpa using e))]
    rw [hX, union_comm]; rfl
  have eY : T24.row (word T) z.val - ((T24.row (word T) y.val &&& T24.row (word T) z.val) + 1 <<< y.val) = wd Y := by
    rw [row_word, row_word, wd_and, one_shl, wd_add (by simp [yy]), wd_sub (union_subset inter_subset_right (by simpa using zy))]
    rw [hY, union_comm]; rfl
  have cX : X.card = 2 := by
    rw [hX, card_sdiff_of_subset (insert_subset yz inter_subset_left), card_insert_of_notMem (by simp [m.loop]), com]
    have := c.1; unfold dgr at this; omega
  have h5 : T24.ctr1 (word T) (wd X) (wd Y) ≠ 0 := by rw [← eX, ← eY]; exact h4
  obtain ⟨x1, hx1, i1, i2⟩ := ix_low (r := X) (card_pos.mp (by omega))
  obtain ⟨x2, hx2⟩ : ∃ x2, X \ {x1} = {x2} := card_eq_one.mp (by rw [card_sdiff_of_subset (by simpa using hx1), cX]; rfl)
  have h6 : (T24.row (word T) x1.val ||| T24.row (word T) x2.val) &&& wd Y = 0 := by
    have : T24.ctr3 (word T) (wd Y) (T24.ix (T24.low (wd X))) (T24.ix (wd X - 1 <<< (T24.ix (T24.low (wd X))))) ≠ 0 := h5
    rw [i1, one_shl, wd_sub (by simpa using hx1), hx2, ix_single] at this
    exact (ifz_ne this).1
  rw [row_word, row_word, wd_or, wd_and, wd_zero] at h6
  intro i j iz jy yi zi yj zj
  by_contra k
  have iX : i ∈ X := by rw [hX, mem_sdiff, mem_insert, mem_inter]; simp [yi, zi, iz]
  have jY : j ∈ Y := by rw [hY, mem_sdiff, mem_insert, mem_inter]; simp [yj, zj, jy]
  have : j ∈ (hood T x1 ∪ hood T x2) ∩ Y := by
    rw [mem_inter, mem_union]; refine ⟨?_, jY⟩
    by_cases h : i = x1
    · exact .inl (by rw [← h]; simpa using k)
    · have : i ∈ X \ {x1} := by simp [iX, h]
      rw [hx2, mem_singleton] at this
      exact .inr (by rw [← this]; simpa using k)
  rw [h6] at this; simp at this
theorem rje_sound {k H : ℕ} (m : Mesh T) {u n : Vertex} {y z : ℕ} (h : T24.rje k (word T) (dw T) u.val n.val y z H ≠ 0) :
    ∃ y' z' : Vertex, dgr T y' = 5 ∧ dgr T z' = 5 ∧ Mesh.Good T y' z' ∧ rkC T u n < rkC T y' z' := by
  obtain ⟨h1, h2⟩ := ifz_ne' h
  obtain ⟨y, z, rfl, rfl, d1, d2, g⟩ := ctr_sound dg m h1
  refine ⟨y, z, d1, d2, g, ?_⟩
  have lt := gt_sound h2
  have B (i : Vertex) := r2_lt T i (dg i)
  have b1 := B u; have b2 := B n; have b3 := B y; have b4 := B z
  unfold rkC
  rcases k with _ | k
  · rw [ekey0, ekey0, kS_word T dg, kS_word T dg, kS_word T dg, kS_word T dg, add_zero, add_zero] at lt
    exact lex (lt_of_mul_lt_mul_right lt (Nat.zero_le _)) (by omega)
  · rw [ekey1, ekey1, kS_word T dg, kS_word T dg, kS_word T dg, kS_word T dg, kT_word, kT_word, kT_word, kT_word] at lt; exact lt
end
end P24.Walk
