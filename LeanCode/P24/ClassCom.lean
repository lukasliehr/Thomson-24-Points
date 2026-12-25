import P24.WalkFlip
/-! # Common neighbours in an admissible triangulation (A23), allowed reductions (A30) -/
namespace P24.Class
open Finset Hull24 Walk
section
variable {T : AdjTable} (A : Adm T)
include A
/-- two common neighbours of a nonadjacent pair that are not adjacent -/
theorem open_pair {v w x y : Vertex} (vw : v ≠ w) (n : T v w = false) (xy : x ≠ y) (n' : T x y = false)
    (vx : T v x = true) (wx : T w x = true) (vy : T v y = true) (wy : T w y = true) :
    ∃ z, hood T z = {v, x, w, y} ∧ hood T v ∩ hood T w = {x, y, z} ∧ z ≠ x ∧ z ≠ y ∧ dgr T z = 4 := by
  have m := A.mesh
  obtain ⟨z, hz⟩ := A.square v x w y vw xy vx (m.rev wx) wy (m.rev vy) n n'
  have mem (u : Vertex) : T z u = true ↔ u = v ∨ u = x ∨ u = w ∨ u = y := by rw [← hood_mem, hz]; simp
  have zx := (mem x).mpr (by simp); have zy := (mem y).mpr (by simp)
  have zv := (mem v).mpr (by simp); have zw := (mem w).mpr (by simp)
  have dz : dgr T z = 4 := by
    unfold dgr; rw [hz]
    exact (card_insert_of_notMem (by simp [m.distinct vx, vw, m.distinct vy])).trans (by
      rw [card_eq_three.mpr ⟨x, w, y, (m.distinct wx).symm, xy, m.distinct wy, rfl⟩])
  refine ⟨z, hz, ?_, m.distinct zx, m.distinct zy, dz⟩
  ext q
  rw [mem_inter, hood_mem, hood_mem, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra k
    push Not at k
    have zq : T z q = false := by
      rw [Bool.eq_false_iff, Ne, mem]
      rintro (h | h | h | h)
      · exact m.distinct h1 h.symm
      · exact k.1 h
      · exact m.distinct h2 h.symm
      · exact k.2.1 h
    obtain ⟨z', hz'⟩ := A.square v z w q vw k.2.2.symm (m.rev zv) zw h2 (m.rev h1) n zq
    have e : T z' z = true := by rw [← hood_mem, hz']; simp
    refine A.four z z' (m.rev e) dz ?_
    change (hood T z').card = 4
    rw [hz']
    exact (card_insert_of_notMem (by simp [(m.distinct zv).symm, vw, m.distinct h1])).trans (by
      rw [card_eq_three.mpr ⟨z, w, q, m.distinct zw, k.2.2.symm, m.distinct h2, rfl⟩])
  · rintro (rfl | rfl | rfl)
    exacts [⟨vx, wx⟩, ⟨vy, wy⟩, ⟨m.rev zv, m.rev zw⟩]
/-- pairwise adjacent common neighbours: at most two -/
theorem clique_pair {v : Vertex} {K : Finset Vertex} (hK : K ⊆ hood T v) (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → T x y = true) : K.card ≤ 2 := by
  by_contra k
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.mp (not_le.mp k)
  have := A.mesh.hood_free v x (hK hx) y (hK hy) z (hK hz) (h x hx y hy xy) (h y hy z hz yz)
  rw [h z hz x hx xz.symm] at this; exact absurd this (by simp)
theorem com_le {v w : Vertex} (vw : v ≠ w) (n : T v w = false) : (hood T v ∩ hood T w).card ≤ 3 := by
  by_cases h : ∃ x ∈ hood T v ∩ hood T w, ∃ y ∈ hood T v ∩ hood T w, x ≠ y ∧ T x y = false
  · obtain ⟨x, hx, y, hy, xy, n'⟩ := h
    rw [mem_inter, hood_mem, hood_mem] at hx hy
    obtain ⟨z, -, e, -⟩ := open_pair A vw n xy n' hx.1 hx.2 hy.1 hy.2
    rw [e]; exact card_le_three
  · push Not at h
    exact (clique_pair A inter_subset_left fun x hx y hy xy => by simpa using h x hx y hy xy).trans (by norm_num)
theorem com23 : Com23 T := ⟨A.mesh.loop, fun _ _ h n => com_le A h n, fun i j e => (A.mesh.adj i j e).le⟩
/-- every deletion is allowed -/
theorem del_ok {y a b c d : Vertex} (e : hood T y = {a, b, c, d}) (f : dgr T y = 4) (ab : a ≠ b) (cd : c ≠ d) (nab : T a b = false) (ncd : T c d = false) :
    Del T y a b c d := by
  have m := A.mesh
  refine ⟨e, f, ab, cd, nab, ncd, ?_⟩
  have mem (u : Vertex) : T y u = true ↔ u = a ∨ u = b ∨ u = c ∨ u = d := by rw [← hood_mem, e]; simp
  obtain ⟨-, n2, n3, n4, n5, -⟩ := four_ne e f
  have ya := (mem a).mpr (by simp); have yb := (mem b).mpr (by simp); have yc := (mem c).mpr (by simp); have yd := (mem d).mpr (by simp)
  -- the link of `y` is the cycle a c b d
  have side (u v u' v' : Vertex) (hu : T y u = true) (un : T u v = false) (he : ({a, b, c, d} : Finset Vertex) = {u, v, u', v'}) : T u u' = true ∧ T u v' = true := by
    have k := m.link_reg (hood_mem.mpr hu)
    have : hood T u ∩ hood T y ⊆ {u', v'} := by
      intro x hx
      rw [e, he, mem_inter, hood_mem] at hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨h, rfl | rfl | h' | h'⟩
      · rw [m.loop] at h; exact absurd h (by simp)
      · rw [un] at h; exact absurd h (by simp)
      · exact .inl h'
      · exact .inr h'
    have := eq_of_subset_of_card_le this (by rw [k]; exact card_le_two)
    have h1 : u' ∈ hood T u ∩ hood T y := by rw [this]; simp
    have h2 : v' ∈ hood T u ∩ hood T y := by rw [this]; simp
    rw [mem_inter, hood_mem] at h1 h2; exact ⟨h1.1, h2.1⟩
  have s1 := side a b c d ya nab rfl
  have s2 := side b a c d yb ((m.sym _ _).trans nab) (by ext x; simp only [mem_insert, mem_singleton]; tauto)
  have sub : ({c, d, y} : Finset Vertex) ⊆ hood T a ∩ hood T b := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_inter, hood_mem, hood_mem]
    rcases hx with rfl | rfl | rfl; exacts [⟨s1.1, s2.1⟩, ⟨s1.2, s2.2⟩, ⟨m.rev ya, m.rev yb⟩]
  refine (eq_of_subset_of_card_le sub ?_).symm
  rw [card_eq_three.mpr ⟨c, d, y, cd, (m.distinct yc).symm, (m.distinct yd).symm, rfl⟩]
  exact com_le A ab nab
/-- a contraction is allowed if no common neighbour has degree 4 -/
theorem con_ok {y z a c : Vertex} (e : T y z = true) (com : hood T y ∩ hood T z = {a, c}) (ha : dgr T a ≠ 4) (hc : dgr T c ≠ 4) : Mesh.Good T y z := by
  have m := A.mesh
  refine ⟨e, fun i j iz jy yi zi yj zj => ?_⟩
  by_contra k
  have k : T i j = true := by simpa using k
  obtain ⟨v, hv⟩ := A.square y i j z jy.symm iz yi k (m.rev zj) (m.rev e) yj ((m.sym _ _).trans zi)
  have mem (u : Vertex) : T v u = true ↔ u = y ∨ u = i ∨ u = j ∨ u = z := by rw [← hood_mem, hv]; simp
  have hd : dgr T v = 4 := by
    unfold dgr; rw [hv]
    exact (card_insert_of_notMem (by simp [m.distinct yi, jy.symm, m.distinct e])).trans (by
      rw [card_eq_three.mpr ⟨i, j, z, m.distinct k, iz, (m.distinct zj).symm, rfl⟩])
  have : v ∈ hood T y ∩ hood T z := mem_inter.mpr ⟨hood_mem.mpr (m.rev ((mem y).mpr (by simp))), hood_mem.mpr (m.rev ((mem z).mpr (by simp)))⟩
  rw [com, mem_insert, mem_singleton] at this
  rcases this with rfl | rfl; exacts [ha hd, hc hd]
/-- the vertices opposite to an edge are not adjacent -/
theorem opp_free {y z p q : Vertex} (e : T y z = true) (com : hood T y ∩ hood T z = {p, q}) (ne : p ≠ q) : T p q = false := by
  have m := A.mesh
  have hp : p ∈ hood T y ∩ hood T z := by rw [com]; simp
  have hq : q ∈ hood T y ∩ hood T z := by rw [com]; simp
  rw [mem_inter, hood_mem, hood_mem] at hp hq
  by_contra k
  have := m.hood_free y z (hood_mem.mpr e) p (hood_mem.mpr hp.1) q (hood_mem.mpr hq.1) hp.2 (by simpa using k)
  rw [m.rev hq.2] at this; exact absurd this (by simp)
/-- every flip is allowed -/
theorem flip_ok {y z p q : Vertex} (e : T y z = true) (hy : dgr T y ≠ 4) (hz : dgr T z ≠ 4) (com : hood T y ∩ hood T z = {p, q}) (ne : p ≠ q) : FlipAt T y z p q := by
  have m := A.mesh
  have full : support T = univ := (Tri.of_adm A).supp.trans (by ext i; simp [i.isLt])
  have pq := opp_free A e com ne
  have hp : p ∈ hood T y ∩ hood T z := by rw [com]; simp
  have hq : q ∈ hood T y ∩ hood T z := by rw [com]; simp
  rw [mem_inter, hood_mem, hood_mem] at hp hq
  refine ⟨m, full, A.linked, A.sep, e, com, ne, pq, ?_⟩
  ext x
  rw [mem_inter, hood_mem, hood_mem, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra k
    push Not at k
    -- a further common neighbour gives a nonadjacent pair with `y` or `z`
    have go (u v : Vertex) (hu : T p u = true ∧ T q u = true) (hv : T p v = true ∧ T q v = true) (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (n : T x u = false) (hd : dgr T v ≠ 4) : False := by
      obtain ⟨w, -, e2, -, -, d4⟩ := open_pair A ne pq xu n h1 h2 hu.1 hu.2
      have : v ∈ hood T p ∩ hood T q := by simp [hv.1, hv.2]
      rw [e2] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      exacts [xv h.symm, uv h.symm, hd (h ▸ d4)]
    have hy' : T p y = true ∧ T q y = true := ⟨m.rev hp.1, m.rev hq.1⟩
    have hz' : T p z = true ∧ T q z = true := ⟨m.rev hp.2, m.rev hq.2⟩
    by_cases xy : T x y = true
    · by_cases xz : T x z = true
      · have : x ∈ hood T y ∩ hood T z := by simp [m.rev xy, m.rev xz]
        rw [com, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · rw [m.loop] at h1; exact absurd h1 (by simp)
        · rw [m.loop] at h2; exact absurd h2 (by simp)
      · exact go z y hz' hy' (m.distinct e).symm k.2 k.1 (by simpa using xz) hy
    · exact go y z hy' hz' (m.distinct e) k.1 k.2 (by simpa using xy) hz
  · rintro (rfl | rfl)
    exacts [⟨m.rev hp.1, m.rev hq.1⟩, ⟨m.rev hp.2, m.rev hq.2⟩]
end
theorem s23 : S23 := fun _ A _ _ h n => com_le A h n
end P24.Class
