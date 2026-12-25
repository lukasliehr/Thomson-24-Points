import P24.WalkStep
/-! # Contraction of a 5-5 edge as the inverse of a split -/
namespace P24.Walk
open Finset Hull24
/-! ### The two halves of the link of the merged vertex -/
structure Halves (R : AdjTable) (u a c : Vertex) (P Q : Finset Vertex) : Prop where
  eq : hood R u = {a, c} ∪ (P ∪ Q)
  p2 : P.card = 2
  q2 : Q.card = 2
  ne : a ≠ c
  aP : a ∉ P
  aQ : a ∉ Q
  cP : c ∉ P
  cQ : c ∉ Q
  ac : R a c = false
  cross : ∀ x ∈ P, ∀ y ∈ Q, R x y = false
  dis : Disjoint P Q
section
variable {R : AdjTable} {u a c : Vertex} {P Q : Finset Vertex} (m : Mesh R)
include m
theorem Halves.swap (H : Halves R u a c P Q) : Halves R u a c Q P :=
  ⟨by rw [H.eq, union_comm P Q], H.q2, H.p2, H.ne, H.aQ, H.aP, H.cQ, H.cP, H.ac, fun x hx y hy => (m.sym _ _).trans (H.cross y hy x hx), H.dis.symm⟩
theorem Halves.near (H : Halves R u a c P Q) {x : Vertex} (hx : x ∈ P) : hood R u ∩ hood R x ⊆ {a, c} ∪ P.erase x ∧ (hood R u ∩ hood R x).card = 2 := by
  have xu : x ∈ hood R u := by rw [H.eq]; simp [hx]
  refine ⟨fun y hy => ?_, by rw [inter_comm]; exact m.link_reg xu⟩
  obtain ⟨h1, h2⟩ := mem_inter.mp hy
  rw [hood_mem] at h2
  rw [H.eq] at h1
  rcases mem_union.mp h1 with h | h
  · exact mem_union_left _ h
  · rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_erase.mpr ⟨(m.distinct h2).symm, h⟩)
    · rw [H.cross x hx y h] at h2; exact absurd h2 (by simp)
theorem Halves.sees (H : Halves R u a c P Q) : ∃ x ∈ P, R a x = true := by
  by_contra no
  push Not at no
  obtain ⟨p, q, pq, e⟩ := card_eq_two.mp H.p2
  have hp : p ∈ P := by rw [e]; simp
  have hq : q ∈ P := by rw [e]; simp
  have key (x y : Vertex) (hx : x ∈ P) (xy : P.erase x = {y}) : c ∈ hood R u ∩ hood R x ∧ y ∈ hood R u ∩ hood R x := by
    obtain ⟨h1, h2⟩ := H.near m hx
    have : hood R u ∩ hood R x ⊆ {c, y} := by
      intro z hz
      have := h1 hz
      rw [xy] at this
      simp only [mem_union, mem_insert, mem_singleton] at this ⊢
      rcases this with (h | h) | h
      · rw [h, mem_inter, hood_mem, hood_mem, m.sym x a] at hz; exact absurd hz.2 (no x hx)
      · exact .inl h
      · exact .inr h
    have := eq_of_subset_of_card_le this (by rw [h2]; exact card_le_two)
    rw [this]; simp
  have k1 := key p q hp (by rw [e]; ext z; simp only [mem_erase, mem_insert, mem_singleton]; constructor
                            · rintro ⟨h, h' | h'⟩; exacts [absurd h' h, h']
                            · rintro rfl; exact ⟨pq.symm, .inr rfl⟩)
  have k2 := key q p hq (by rw [e]; ext z; simp only [mem_erase, mem_insert, mem_singleton]; constructor
                            · rintro ⟨h, h' | h'⟩; exacts [h', absurd h' h]
                            · rintro rfl; exact ⟨pq, .inl rfl⟩)
  rw [mem_inter, mem_inter] at k1 k2
  have := m.hood_free u c k1.1.1 p k2.2.1 q k1.2.1 (m.rev (hood_mem.mp k1.1.2)) (hood_mem.mp k1.2.2)
  exact absurd (this.symm.trans (hood_mem.mp k2.1.2)) (by simp)
end
theorem Link6.reverse {R : AdjTable} {u a j k c m l : Vertex} (L : Link6 R u a j k c m l) : Link6 R u a l m c k j :=
  ⟨by rw [L.hood_eq]; ext x; simp only [mem_insert, mem_singleton]; tauto, L.card, by rw [L.ca, pair_comm], L.cl, L.cj⟩
section
variable {R : AdjTable} {u a c j k c' q l : Vertex} {P Q : Finset Vertex} (m : Mesh R)
include m
theorem Halves.aux (H : Halves R u a c P Q) (L : Link6 R u a j k c' q l) (nd : [a, j, k, c', q, l].Nodup) (hj : j ∈ P) (hl : l ∈ Q) : k ≠ c := by
  intro kc
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := nd
  have split {x : Vertex} (hx : x ∈ hood R u) (xa : x ≠ a) (xc : x ≠ c) : x ∈ P ∨ x ∈ Q := by
    rw [H.eq, mem_union, mem_insert, mem_singleton, mem_union] at hx; tauto
  have hq : q ∈ hood R u ∩ hood R l := by rw [L.cl]; simp
  rw [mem_inter, hood_mem (i := l)] at hq
  have qQ : q ∈ Q := by
    refine (split hq.1 (Ne.symm n4) (fun e => n11 (kc.trans e.symm))).resolve_left fun h => ?_
    have := H.cross q h l hl
    rw [m.sym, this] at hq; exact absurd hq.2 (by simp)
  have hc : c' ∈ hood R u := by rw [L.hood_eq]; simp
  have c'P : c' ∈ P := by
    refine (split hc (Ne.symm n3) (fun e => n10 (kc.trans e.symm))).resolve_right fun h => ?_
    have : ({c', q, l} : Finset Vertex) ⊆ Q := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exacts [h, qQ, hl]
    have := card_le_card this
    rw [H.q2, card_eq_three.mpr ⟨c', q, l, n13, n14, n15, rfl⟩] at this; omega
  obtain ⟨h1, h2⟩ := H.near m c'P
  have eP : P = {j, c'} := (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [hj, c'P]) (by rw [H.p2, card_pair n7])).symm
  have : hood R u ∩ hood R c' ⊆ {c, j} := by
    intro z hz
    have := h1 hz
    simp only [mem_union, mem_insert, mem_singleton, mem_erase, eP] at this ⊢
    rcases this with (h | h) | ⟨h, h' | h'⟩
    · rw [h, mem_inter, hood_mem, hood_mem] at hz
      have : c' ∈ hood R u ∩ hood R a := mem_inter.mpr ⟨hc, hood_mem.mpr ((m.sym _ _).trans hz.2)⟩
      rw [L.ca, mem_insert, mem_singleton] at this
      exact absurd this (by rintro (h | h); exacts [n7 h.symm, n14 h])
    · exact .inl h
    · exact .inr h'
    · exact absurd h' h
  have := eq_of_subset_of_card_le this (by rw [h2]; exact card_le_two)
  have hj' : j ∈ hood R u ∩ hood R c' := by rw [this]; simp
  rw [mem_inter, hood_mem (i := c')] at hj'
  have : c' ∈ hood R u ∩ hood R j := mem_inter.mpr ⟨hc, hood_mem.mpr (m.rev hj'.2)⟩
  rw [L.cj, mem_insert, mem_singleton] at this
  rcases this with h | h; exacts [n3 h.symm, n10 h.symm]
theorem Halves.main (H : Halves R u a c P Q) (L : Link6 R u a j k c' q l) (nd : [a, j, k, c', q, l].Nodup) (hj : j ∈ P) : c' = c ∧ P = {j, k} := by
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd'
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := nd'
  have split {x : Vertex} (hx : x ∈ hood R u) (xa : x ≠ a) (xc : x ≠ c) : x ∈ P ∨ x ∈ Q := by
    rw [H.eq, mem_union, mem_insert, mem_singleton, mem_union] at hx; tauto
  have hl : l ∈ Q := by
    obtain ⟨x, hx, e⟩ := (H.swap m).sees m
    have : x ∈ hood R u ∩ hood R a := mem_inter.mpr ⟨by rw [H.eq]; simp [hx], hood_mem.mpr e⟩
    rw [L.ca, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd hx (disjoint_left.mp H.dis hj)
    · exact hx
  have kc := H.aux m L nd hj hl
  have nd2 : [a, l, q, c', k, j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨n5, n4, n3, n2, n1⟩, ⟨Ne.symm n15, Ne.symm n14, Ne.symm n12, Ne.symm n9⟩, ⟨Ne.symm n13, Ne.symm n11, Ne.symm n8⟩, ⟨Ne.symm n10, Ne.symm n7⟩, Ne.symm n6⟩
  have qc := (H.swap m).aux m L.reverse nd2 hl hj
  have hk : k ∈ hood R u ∩ hood R j := by rw [L.cj]; simp
  have hq : q ∈ hood R u ∩ hood R l := by rw [L.cl]; simp
  rw [mem_inter, hood_mem (i := j)] at hk
  rw [mem_inter, hood_mem (i := l)] at hq
  have kP : k ∈ P := (split hk.1 (Ne.symm n2) kc).resolve_right fun h => by
    rw [H.cross j hj k h] at hk; exact absurd hk.2 (by simp)
  have qQ : q ∈ Q := (split hq.1 (Ne.symm n4) qc).resolve_left fun h => by
    have := H.cross q h l hl
    rw [m.sym, this] at hq; exact absurd hq.2 (by simp)
  refine ⟨?_, (eq_of_subset_of_card_le (by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [hj, kP]) (by rw [H.p2, card_pair n6])).symm⟩
  have : c ∈ hood R u := by rw [H.eq]; simp
  rw [L.hood_eq] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h | h | h | h | h
  · exact absurd h.symm H.ne
  · exact absurd hj (h ▸ H.cP)
  · exact absurd kP (h ▸ H.cP)
  · exact h.symm
  · exact absurd qQ (h ▸ H.cQ)
  · exact absurd hl (h ▸ H.cQ)
end

/-! ### The halves of a contraction -/
section
variable {T : AdjTable} {u v a c : Vertex}
theorem con_comm (C : Contractible T u v a c) : Contractible T u v c a :=
  ⟨C.sym, C.loop, C.edge, C.ab.symm, fun i => (C.common i).trans or_comm, (C.sym _ _).trans C.nonedge, C.left, C.right, C.square⟩
theorem con_flip (C : Contractible T u v a c) : Contractible (rel (Equiv.swap u v) T) u v a c := by
  have ha := C.marker (.inl rfl); have hc := C.marker (.inr rfl)
  have uv := C.distinct
  have sa : Equiv.swap u v a = a := Equiv.swap_apply_of_ne_of_ne ha.1 ha.2.1
  have sc : Equiv.swap u v c = c := Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1
  have R (i j : Vertex) : rel (Equiv.swap u v) T i j = T (Equiv.swap u v i) (Equiv.swap u v j) := rfl
  refine ⟨fun i j => C.sym _ _, fun i => C.loop _, by rw [R]; simpa using (C.sym _ _).trans C.edge, C.ab, fun i => ?_, by rw [R, sa, sc]; exact C.nonedge, ?_, ?_, ?_⟩
  · rw [R, R, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm, C.common]
    constructor
    · rintro (h | h)
      · left; rw [← sa] at h; exact (Equiv.swap u v).injective h
      · right; rw [← sc] at h; exact (Equiv.swap u v).injective h
    · rintro (rfl | rfl); exacts [.inl sa, .inr sc]
  · obtain ⟨j, ju, h1, h2⟩ := C.right
    have jv : j ≠ v := fun e => by rw [e, C.loop] at h2; exact absurd h2 (by simp)
    refine ⟨j, jv, ?_⟩
    rw [R, R, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ju jv]; exact ⟨h2, h1⟩
  · obtain ⟨j, jv, h1, h2⟩ := C.left
    have ju : j ≠ u := fun e => by rw [e, C.loop] at h1; exact absurd h1 (by simp)
    refine ⟨j, ju, ?_⟩
    rw [R, R, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ju jv]; exact ⟨h2, h1⟩
  · intro i j iv ju h1 h2 h3 h4
    rw [R, Equiv.swap_apply_left] at h1 h3
    rw [R, Equiv.swap_apply_right] at h2 h4
    rw [R, C.sym]
    exact C.square _ _ (fun e => ju ((Equiv.swap u v).injective (by rw [e, Equiv.swap_apply_left]))) (fun e => iv ((Equiv.swap u v).injective (by rw [e, Equiv.swap_apply_right]))) h4 h3 h2 h1
/-- the neighbours of `v` alone -/
def half (T : AdjTable) (u v a c : Vertex) : Finset Vertex := hood T v \ {u, a, c}
theorem mem_half {x : Vertex} : x ∈ half T u v a c ↔ T v x = true ∧ x ≠ u ∧ x ≠ a ∧ x ≠ c := by simp [half]
theorem half_card (C : Contractible T u v a c) (h : dgr T v = 5) : (half T u v a c).card = 2 ∧ hood T v = insert u ({a, c} ∪ half T u v a c) := by
  have ha := C.marker (.inl rfl); have hc := C.marker (.inr rfl)
  have s : ({u, a, c} : Finset Vertex) ⊆ hood T v := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [hood_mem]
    rcases hx with rfl | rfl | rfl; exacts [(C.sym _ _).trans C.edge, ha.2.2.2, hc.2.2.2]
  constructor
  · have := card_sdiff_add_card_eq_card s
    rw [card_eq_three.mpr ⟨u, a, c, ha.1.symm, hc.1.symm, C.ab, rfl⟩] at this
    unfold half; unfold dgr at h; omega
  · ext x
    simp only [mem_insert, mem_union, mem_singleton, mem_half, hood_mem]
    constructor
    · intro h; tauto
    · rintro (rfl | (rfl | rfl) | h)
      exacts [(C.sym _ _).trans C.edge, ha.2.2.2, hc.2.2.2, h.1]
theorem half_alone (C : Contractible T u v a c) {x : Vertex} (hx : x ∈ half T u v a c) : T u x = false ∧ x ≠ v := by
  rw [mem_half] at hx
  refine ⟨?_, fun e => by rw [e, C.loop] at hx; exact absurd hx.1 (by simp)⟩
  by_contra k
  have := (C.common x).mp ⟨by simpa using k, hx.1⟩
  tauto
theorem halves (C : Contractible T u v a c) (hu : dgr T u = 5) (hv : dgr T v = 5) : Halves (merge T u v) u a c (half T u v a c) (half T v u a c) := by
  have ha := C.marker (.inl rfl); have hc := C.marker (.inr rfl)
  obtain ⟨p2, pe⟩ := half_card C hv
  have q : (half T v u a c).card = 2 ∧ hood T u = insert v ({a, c} ∪ half T v u a c) := by
    have s : ({v, a, c} : Finset Vertex) ⊆ hood T u := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [hood_mem]
      rcases hx with rfl | rfl | rfl; exacts [C.edge, ha.2.2.1, hc.2.2.1]
    constructor
    · have := card_sdiff_add_card_eq_card s
      rw [card_eq_three.mpr ⟨v, a, c, ha.2.1.symm, hc.2.1.symm, C.ab, rfl⟩] at this
      unfold half; unfold dgr at hu; omega
    · ext x
      simp only [mem_insert, mem_union, mem_singleton, mem_half, hood_mem]
      constructor
      · intro h; tauto
      · rintro (rfl | (rfl | rfl) | h)
        exacts [C.edge, ha.2.2.1, hc.2.2.1, h.1]
  obtain ⟨q2, qe⟩ := q
  have alone {x : Vertex} (hx : x ∈ half T v u a c) : T v x = false ∧ x ≠ u := by
    rw [mem_half] at hx
    refine ⟨?_, fun e => by rw [e, C.loop] at hx; exact absurd hx.1 (by simp)⟩
    by_contra k
    have := (C.common x).mp ⟨hx.1, by simpa using k⟩
    tauto
  refine ⟨?_, p2, q2, C.ab, fun h => (mem_half.mp h).2.2.1 rfl, fun h => (mem_half.mp h).2.2.1 rfl, fun h => (mem_half.mp h).2.2.2 rfl, fun h => (mem_half.mp h).2.2.2 rfl,
    C.marked_nonedge, fun x hx y hy => ?_, ?_⟩
  · rw [C.merged_head, pe, qe]
    ext x
    simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro ((rfl | rfl) | h | h)
      · exact .inl ⟨ha.2.1, .inr (.inl (.inl rfl))⟩
      · exact .inl ⟨hc.2.1, .inr (.inl (.inr rfl))⟩
      · exact .inr ⟨(mem_half.mp h).2.1, .inr (.inr h)⟩
      · exact .inl ⟨(mem_half.mp h).2.1, .inr (.inr h)⟩
  · obtain ⟨x1, x2⟩ := half_alone C hx
    obtain ⟨y1, y2⟩ := alone hy
    rw [mem_half] at hx hy
    rw [C.merge_off hx.2.1 x2 y2 hy.2.1, C.sym]
    exact C.square y x hy.2.1 hx.2.1 hy.1 y1 x1 hx.1
  · rw [disjoint_left]; intro x hx hy
    have := (half_alone C hx).1
    rw [(mem_half.mp hy).1] at this; exact absurd this (by simp)
end
end P24.Walk
