import P24.WalkIso
import P24.WalkMove
/-! # Families of triangulations, reductions as contractions, extensions as their inverses -/
namespace P24.Walk
open Finset Hull24

/-! ### Triangulations of order `n` on the labels `0, ..., n-1` -/
def lows (n : ℕ) : Finset Vertex := univ.filter fun i => i.val < n
@[simp] theorem mem_lows {n : ℕ} {i : Vertex} : i ∈ lows n ↔ i.val < n := by simp [lows]
theorem card_lows {n : ℕ} (h : n ≤ 24) : (lows n).card = n := by
  have : lows n = univ.image (Fin.castLE h) := by
    ext i; simp only [mem_lows, mem_image, mem_univ, true_and]
    exact ⟨fun k => ⟨⟨i, k⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  rw [this, card_image_of_injective _ (Fin.castLE_injective h), card_univ, Fintype.card_fin]
structure Tri (n : ℕ) (T : AdjTable) : Prop where
  mesh : Mesh T
  conn : Linked T (support T)
  sep : Separates T
  supp : support T = lows n
  high : ∀ i, dgr T i ≤ 7
  sum : ∑ i, dgr T i + 12 = 6 * n
/-- the family: at most one vertex of degree 7 -/
structure Fam (n : ℕ) (T : AdjTable) : Prop extends Tri n T where
  one7 : (dset T 7).card ≤ 1
theorem hood_empty {T : AdjTable} {i : Vertex} : hood T i = ∅ ↔ i ∉ support T := by
  rw [mem_support, eq_empty_iff_forall_notMem]; simp
section
variable {n : ℕ} {T : AdjTable}
theorem Tri.low (t : Tri n T) {i : Vertex} (h : i.val < n) : 4 ≤ dgr T i := t.mesh.min i (by rw [t.supp]; simpa using h)
theorem Tri.zero (t : Tri n T) {i : Vertex} (h : n ≤ i.val) : hood T i = ∅ := by rw [hood_empty, t.supp, mem_lows]; omega
theorem Tri.dg0 (t : Tri n T) {i : Vertex} (h : n ≤ i.val) : dgr T i = 0 := by unfold dgr; rw [t.zero h]; rfl
theorem Tri.lt (t : Tri n T) {i : Vertex} (h : dgr T i ≠ 0) : i.val < n := by by_contra k; exact h (t.dg0 (not_lt.mp k))
theorem Tri.dg (t : Tri n T) : ∀ i, dgr T i = 0 ∨ (4 ≤ dgr T i ∧ dgr T i ≤ 7) := fun i => by
  by_cases h : i.val < n
  · exact .inr ⟨t.low h, t.high i⟩
  · exact .inl (t.dg0 (not_lt.mp h))
theorem Tri.off (t : Tri n T) {i : Vertex} (h : n ≤ i.val) : Off T i := ⟨t.mesh.sym, t.mesh.loop, fun j => by
  by_contra k; have : j ∈ hood T i := by simpa using k
  rw [t.zero h] at this; simp at this⟩
theorem sum_support (T : AdjTable) : ∑ i ∈ support T, (hood T i).card = ∑ i, dgr T i :=
  sum_subset (subset_univ _) fun i _ h => by rw [hood_empty.mpr h]; rfl
theorem fixed_lows {σ : Equiv.Perm Vertex} (h : ∀ i, n ≤ i.val → σ i = i) (i : Vertex) : σ i ∈ lows n ↔ i ∈ lows n := by
  rw [mem_lows, mem_lows]
  constructor
  · intro k; by_contra c; rw [h i (not_lt.mp c)] at k; exact c k
  · intro k; by_contra c
    have := h _ (not_lt.mp c)
    rw [σ.injective this] at c; exact c k
theorem Tri.rel (t : Tri n T) {σ : Equiv.Perm Vertex} (h : ∀ i, n ≤ i.val → σ i = i) : Tri n (rel σ T) := by
  have s : support (Walk.rel σ T) = lows n := by
    rw [support_rel, t.supp]; ext i; rw [mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [← fixed_lows h]; simpa using hx
    · intro hi; exact ⟨σ i, (fixed_lows h i).mpr hi, by simp⟩
  refine ⟨mesh_rel σ t.mesh, ?_, sep_rel σ t.sep, s, fun i => (dgr_rel σ T i).trans_le (t.high _), ?_⟩
  · rw [support_rel]; exact linked_rel σ t.conn
  · rw [(sum_congr rfl fun i _ => dgr_rel σ T i).trans (Equiv.sum_comp σ _)]; exact t.sum
theorem Fam.rel (t : Fam n T) {σ : Equiv.Perm Vertex} (h : ∀ i, n ≤ i.val → σ i = i) : Fam n (rel σ T) :=
  ⟨t.toTri.rel h, by rw [dset_rel, card_map]; exact t.one7⟩
theorem Tri.of_adm (A : Adm T) : Tri 24 T := by
  have s : support T = univ := by
    ext i; simp only [mem_univ, iff_true]; by_contra k
    have := A.low i; unfold deg at this; rw [hood_empty.mpr k] at this; simp at this
  exact ⟨A.mesh, by rw [s]; exact A.linked, A.sep, by rw [s]; ext i; simp [i.isLt], A.high, by
    have := A.sum; change ∑ i, dgr T i = 132 at this; omega⟩
end

/-! ### Contractions -/
section
variable {n : ℕ} {T : AdjTable} {u v a b c d : Vertex}
theorem merge_dgr (C : Contractible T u v a b) {i : Vertex} (iu : i ≠ u) (iv : i ≠ v) : dgr (merge T u v) i + (if i = a ∨ i = b then 1 else 0) = dgr T i := C.row_size iu iv
theorem merge_dgr_u (C : Contractible T u v a b) : dgr (merge T u v) u + 4 = dgr T u + dgr T v := C.head_size
theorem merge_dgr_v : dgr (merge T u v) v = 0 := by
  unfold dgr; rw [card_eq_zero]; ext j; simp [merge]
theorem Tri.merge (t : Tri (n+1) T) (C : Contractible T u v a b) (hv : v.val = n) (hd : dgr T u + dgr T v ≤ 11) : Tri n (merge T u v) := by
  have s : support (Hull24.merge T u v) = lows n := by
    rw [C.merge_support, t.supp]; ext i; simp only [mem_erase, mem_lows, Ne, Fin.ext_iff]; omega
  refine ⟨C.merge_mesh t.mesh, C.merge_conn t.conn, C.merge_separates t.mesh t.sep, s, fun i => ?_, ?_⟩
  · by_cases iv : i = v
    · rw [iv, merge_dgr_v]; omega
    · by_cases iu : i = u
      · have := merge_dgr_u C; rw [iu]; omega
      · have := merge_dgr C iu iv; have := t.high i; omega
  · have w := C.weight (by
      rw [sum_support, t.supp, card_lows (by have := v.isLt; omega)]; exact t.sum)
    rw [sum_support, s, card_lows (by have := v.isLt; omega)] at w; exact w
/-- contraction of an edge at a vertex of degree 4 -/
structure Del (T : AdjTable) (y a b c d : Vertex) : Prop where
  hood_eq : hood T y = {a, b, c, d}
  four : dgr T y = 4
  ab : a ≠ b
  cd : c ≠ d
  nab : T a b = false
  ncd : T c d = false
  free : hood T a ∩ hood T b = {c, d, y}
theorem four_ne {y a b c d : Vertex} (e : hood T y = {a, b, c, d}) (f : dgr T y = 4) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key (h : ({a, b, c, d} : Finset Vertex).card ≤ 3) : False := by unfold dgr at f; rw [e] at f; omega
  have c3 (x y z : Vertex) : ({x, y, z} : Finset Vertex).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply key
  · rw [insert_eq_of_mem (by simp)]; exact c3 _ _ _
  · rw [insert_eq_of_mem (by simp)]; exact c3 _ _ _
  · rw [insert_eq_of_mem (by simp)]; exact c3 _ _ _
  · rw [insert_eq_of_mem (s := {b, d}) (by simp)]; exact c3 _ _ _
  · rw [insert_eq_of_mem (s := {c, b}) (by simp)]; exact c3 _ _ _
  · rw [insert_eq_of_mem (s := {c}) (by simp)]; exact c3 _ _ _
section
variable (m : Mesh T) {y : Vertex} (D : Del T y a b c d)
include m D
theorem Del.com : hood T a ∩ hood T y = {c, d} := by
  have ay : T a y = true := by rw [m.sym]; have : a ∈ hood T y := by rw [D.hood_eq]; simp
                               simpa using this
  have k := m.adj _ _ ay
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [mem_inter, D.hood_eq] at hx
    simp only [hood_mem, mem_insert, mem_singleton] at hx ⊢
    rcases hx.2 with rfl | rfl | h | h
    · rw [m.loop] at hx; exact absurd hx.1 (by simp)
    · rw [D.nab] at hx; exact absurd hx.1 (by simp)
    · exact .inl h
    · exact .inr h
  · rw [k]; exact card_le_two
theorem Del.contract : Contractible T a y c d := by
  have ay : T a y = true := by rw [m.sym]; have : a ∈ hood T y := by rw [D.hood_eq]; simp
                               simpa using this
  have yb : T y b = true := by have : b ∈ hood T y := by rw [D.hood_eq]; simp
                               simpa using this
  refine ⟨m.sym, m.loop, ay, D.cd, fun i => ?_, D.ncd, ?_, ⟨b, D.ab.symm, D.nab, yb⟩, ?_⟩
  · have := congrArg (fun s => i ∈ s) (D.com m); simpa using this
  · obtain ⟨i, h1, h2, h3⟩ := m.exclusive_exists ay; exact ⟨i, h1, h2, h3⟩
  · intro i j iy ja ai yi aj yj
    have hj : j ∈ hood T y := by simpa using yj
    rw [D.hood_eq] at hj
    simp only [mem_insert, mem_singleton] at hj
    have cda (x : Vertex) (hx : x = c ∨ x = d) : T a x = true := by
      have : x ∈ hood T a ∩ hood T y := by rw [D.com m]; simpa using hx
      simpa using (mem_inter.mp this).1
    rcases hj with h | h | h | h
    · exact absurd h ja
    · subst h
      by_contra k
      have : i ∈ hood T a ∩ hood T j := by rw [mem_inter]; exact ⟨by simpa using ai, by rw [hood_mem, m.sym]; simpa using k⟩
      rw [D.free] at this
      simp only [mem_insert, mem_singleton] at this
      have yy (x : Vertex) (hx : x = c ∨ x = d) : T y x = true := by
        have : x ∈ hood T y := by rw [D.hood_eq]; simp only [mem_insert, mem_singleton]; tauto
        simpa using this
      rcases this with h | h | h
      · rw [h, yy c (.inl rfl)] at yi; exact Bool.noConfusion yi
      · rw [h, yy d (.inr rfl)] at yi; exact Bool.noConfusion yi
      · exact iy h
    · rw [cda j (.inl h)] at aj; exact Bool.noConfusion aj
    · rw [cda j (.inr h)] at aj; exact Bool.noConfusion aj
/-- the insertion undoes the deletion -/
theorem Del.insert_eq : insT (merge T a y) y a b ({a, b} ∪ {c, d}) = T := by
  have cont := D.contract m
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne D.hood_eq D.four
  have hy (x : Vertex) : T y x = true ↔ x ∈ ({a, b} ∪ {c, d} : Finset Vertex) := by
    rw [← hood_mem, D.hood_eq]; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have ya : a ≠ y := fun e => by have := (hy a).mpr (by simp); rw [e, m.loop] at this; exact Bool.noConfusion this
  have cda (x : Vertex) (hx : x = c ∨ x = d) : T a x = true := by
    have : x ∈ hood T a ∩ hood T y := by rw [D.com m]; simpa using hx
    simpa using (mem_inter.mp this).1
  -- the row of `a`
  have rowa (j : Vertex) (jy : j ≠ y) (jb : j ≠ b) : Hull24.merge T a y a j = T a j := by
    rw [Bool.eq_iff_iff, cont.merged_neighbor]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact h3
      · have := (hy j).mp h3
        simp only [mem_union, mem_insert, mem_singleton] at this
        rcases this with (h | h) | h
        · exact absurd h h1
        · exact absurd h jb
        · exact cda j h
    · intro h; exact ⟨fun e => by rw [e, m.loop] at h; exact Bool.noConfusion h, jy, .inl h⟩
  funext i j
  unfold insT
  by_cases i1 : i = y
  · rw [if_pos i1, i1, Bool.eq_iff_iff, decide_eq_true_iff, hy]
  by_cases j1 : j = y
  · rw [if_neg i1, if_pos j1, j1, Bool.eq_iff_iff, decide_eq_true_iff, m.sym, hy]
  rw [if_neg i1, if_neg j1]
  by_cases e : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  · rw [if_pos e]; rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D.nab.symm
    · rw [m.sym]; exact D.nab.symm
  rw [if_neg e]
  by_cases i2 : i = a
  · subst i2; exact rowa j j1 fun h => e (.inl ⟨rfl, h⟩)
  by_cases j2 : j = a
  · subst j2; rw [cont.merged_sym, m.sym i j]; exact rowa i i1 fun h => e (.inr ⟨h, rfl⟩)
  exact cont.merge_off i2 i1 j2 j1
end
/-- the split undoes the contraction of an edge -/
theorem split_eq (C : Contractible T u v a c) {M : Finset Vertex} (hM : hood T v = insert u ({a, c} ∪ M)) (uM : u ∉ M)
    (aM : a ∉ M) (cM : c ∉ M) : splT (merge T u v) v u (insert u ({a, c} ∪ M)) M = T := by
  have sym := C.sym
  have hv (x : Vertex) : T v x = true ↔ x ∈ insert u ({a, c} ∪ M) := by rw [← hood_mem, hM]
  have uv := C.distinct
  have onlyM (x : Vertex) (h : x ∈ M) : T u x = false := by
    by_contra k
    have := (C.common x).mp ⟨by simpa using k, (hv x).mpr (by simp [h])⟩
    rcases this with rfl | rfl
    · exact aM h
    · exact cM h
  have rowu (j : Vertex) (ju : j ≠ u) (jv : j ≠ v) (jM : j ∉ M) : Hull24.merge T u v u j = T u j := by
    rw [Bool.eq_iff_iff, C.merged_neighbor]
    constructor
    · rintro ⟨_, _, h | h⟩
      · exact h
      · have := (hv j).mp h
        simp only [mem_insert, mem_union, mem_singleton] at this
        rcases this with h | (h | h) | h
        · exact absurd h ju
        · exact ((C.common j).mpr (.inl h)).1
        · exact ((C.common j).mpr (.inr h)).1
        · exact absurd h jM
    · intro h; exact ⟨ju, jv, .inl h⟩
  funext i j
  unfold splT
  by_cases i1 : i = v
  · rw [if_pos i1, i1, Bool.eq_iff_iff, decide_eq_true_iff, hv]
  by_cases j1 : j = v
  · rw [if_neg i1, if_pos j1, j1, Bool.eq_iff_iff, decide_eq_true_iff, sym, hv]
  rw [if_neg i1, if_neg j1]
  by_cases e : (i = u ∧ j ∈ M) ∨ (j = u ∧ i ∈ M)
  · rw [if_pos e]; rcases e with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (onlyM j h).symm
    · rw [sym]; exact (onlyM i h).symm
  rw [if_neg e]
  by_cases ij : i = j
  · subst ij; rw [C.loop]; simp [merge]
  by_cases i2 : i = u
  · subst i2; exact rowu j (Ne.symm ij) j1 fun h => e (.inl ⟨rfl, h⟩)
  by_cases j2 : j = u
  · subst j2; rw [C.merged_sym, sym i j]; exact rowu i ij i1 fun h => e (.inr ⟨rfl, h⟩)
  exact C.merge_off i2 i1 j2 j1
/-- both vertices of a contracted edge play the same role -/
theorem merge_swap (sym : ∀ i j, T i j = T j i) (u v : Vertex) : merge (rel (Equiv.swap u v) T) u v = merge T u v := by
  by_cases uv : u = v
  · subst uv; rw [Equiv.swap_self]; rfl
  funext i j
  unfold merge rel
  by_cases h : i = v ∨ j = v ∨ i = j
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  simp only [not_or] at h
  by_cases iu : i = u
  · rw [if_pos iu, if_pos iu, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (fun e => h.2.2 (iu.trans e.symm)) h.2.1, Bool.or_comm]
  · rw [if_neg iu, if_neg iu, Equiv.swap_apply_of_ne_of_ne iu h.1]
    by_cases ju : j = u
    · rw [if_pos ju, if_pos ju, Equiv.swap_apply_left, Equiv.swap_apply_right, Bool.or_comm]
    · rw [if_neg ju, if_neg ju, Equiv.swap_apply_of_ne_of_ne ju h.2.1]
theorem merge_rel (σ : Equiv.Perm Vertex) (T : AdjTable) (u v : Vertex) : rel σ (merge T (σ u) (σ v)) = merge (rel σ T) u v := by
  funext i j; simp only [rel, merge, σ.injective.eq_iff]
end
end P24.Walk
