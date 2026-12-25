import P24.WalkGap
/-! # Existence of reductions: a vertex of degree 4 can be deleted; without
such vertices there is a good edge between two vertices of degree 5 -/
noncomputable section
namespace P24.Walk.Layers
open P24.Hull24 Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}
theorem Minimal.good (m : Mesh G) (h : Side G S A) (n : Minimal G S A) (hi : i ∈ A) (hj : j ∈ A) (e : G i j = true) : Mesh.Good G i j := by
  refine ⟨e, ?_⟩
  intro u v uj vi iu ju iv jv
  apply Bool.eq_false_iff.mpr
  intro k
  have q : Square G i j v u := ⟨e, jv, m.rev k, m.rev iu, iv, ju, vi.symm, uj.symm⟩
  exact n hi q (h.hood_le m hj (hood_mem.mpr jv))
theorem Side.minimal (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) (le : A.card ≤ 8) : Minimal G (four x y z w) A := by
  by_contra m
  unfold Minimal at m
  push Not at m
  obtain ⟨a,aa,b,c,d,r,bc⟩ := m
  have sub : four a b c d ⊆ four x y z w ∪ A := by
    intro v hv
    simp only [four,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact mem_union_right _ aa
    · exact h.hood_le s.m aa (hood_mem.mpr r.a)
    · exact bc
    · exact h.hood_le s.m aa (hood_mem.mpr (s.m.rev r.d))
  have non : ¬ four x y z w ⊆ four a b c d := by
    intro le
    have e := eq_of_subset_of_card_le le ((r.size s.m).trans (q.size s.m).symm).le
    exact h.away aa (e.symm ▸ (by simp [four] : a ∈ four a b c d))
  obtain ⟨v,vi,vo⟩ := not_subset.mp non
  obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (r.ring s.m) sub vi vo
  have lt : U ⊂ A := ⟨ua,fun ba => hu.away (ba aa) (by simp [four])⟩
  have := card_lt_card lt
  have := hu.eight s r
  omega
theorem Minimal.inner (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A) (le : A.card ≤ 8) :
    ∃ i j, Mesh.Good G i j ∧ (hood G i).card = 5 ∧ (hood G j).card = 5 := by
  obtain ⟨v, av, hv⟩ := deep s q h m
  have vv : v ∉ hood G v := by simp [s.m.loop]
  have sub : insert v (hood G v) ⊆ A := insert_subset av hv
  have c1 : (insert v (hood G v)).card = (hood G v).card + 1 := card_insert_of_notMem vv
  have c2 := card_sdiff_add_card_eq_card sub
  have lv := s.low v (h.active av)
  -- degree of a vertex of the side
  have split (i) (hi : i ∈ A) (K : Finset Vertex) (hK : ∀ j ∈ hood G i, j ∈ A → j ∈ K) : (hood G i).card ≤ 2 + K.card := by
    have : hood G i ⊆ (hood G i ∩ four x y z w) ∪ K := fun j hj =>
      (mem_union.mp (h.hood_le s.m hi hj)).elim (fun t => mem_union_left _ (mem_inter.mpr ⟨hj, t⟩)) (fun t => mem_union_right _ (hK j hj t))
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (anchor_bound s q h m hi) _))
  by_cases d7 : 7 ≤ (hood G v).card
  · have all : insert v (hood G v) = A := eq_of_subset_of_card_le sub (by omega)
    have five (i) (hi : i ∈ hood G v) : (hood G i).card = 5 := by
      have k := split i (hv hi) (insert v (hood G i ∩ hood G v)) (fun j hj ja => by
        rw [← all, mem_insert] at ja
        exact mem_insert.mpr (ja.imp id fun t => mem_inter.mpr ⟨hj, t⟩))
      have := card_insert_le v (hood G i ∩ hood G v)
      rw [s.m.link_reg hi] at this
      have := s.low i (h.active (hv hi)); omega
    obtain ⟨i, hi⟩ : (hood G v).Nonempty := card_pos.mp (by omega)
    obtain ⟨j, hj⟩ : (hood G i ∩ hood G v).Nonempty := card_pos.mp (by rw [s.m.link_reg hi]; decide)
    rw [mem_inter] at hj
    exact ⟨i, j, m.good s.m h (hv hi) (hv hj.2) (hood_mem.mp hj.1), five i hi, five j hj.2⟩
  -- a remaining vertex
  have rest (i) (hi : i ∈ A \ insert v (hood G v)) : (hood G i).card ≤ 2 + 2 + (hood G i ∩ (A \ insert v (hood G v))).card := by
    obtain ⟨ia, io⟩ := mem_sdiff.mp hi
    rw [mem_insert, not_or, hood_mem, Bool.not_eq_true] at io
    have k := split i ia ((hood G v ∩ hood G i) ∪ (hood G i ∩ (A \ insert v (hood G v)))) (fun j hj ja => by
      by_cases jv : j ∈ hood G v
      · exact mem_union_left _ (mem_inter.mpr ⟨jv, hj⟩)
      · refine mem_union_right _ (mem_inter.mpr ⟨hj, mem_sdiff.mpr ⟨ja, ?_⟩⟩)
        rw [mem_insert, not_or]; refine ⟨?_, jv⟩
        rintro rfl; rw [hood_mem, s.m.sym, io.2] at hj; exact absurd hj (by simp))
    have := card_union_le (hood G v ∩ hood G i) (hood G i ∩ (A \ insert v (hood G v)))
    have := common_le s m av ia (Ne.symm io.1) io.2
    omega
  have eight := h.eight s q
  obtain ⟨i, hi⟩ : (A \ insert v (hood G v)).Nonempty := card_pos.mp (by omega)
  have ii : hood G i ∩ (A \ insert v (hood G v)) ⊆ (A \ insert v (hood G v)).erase i := fun j hj =>
    mem_erase.mpr ⟨fun e => by rw [e, mem_inter, hood_mem, s.m.loop] at hj; exact absurd hj.1 (by simp), (mem_inter.mp hj).2⟩
  have l1 := card_le_card ii
  rw [card_erase_of_mem hi] at l1
  have r1 := rest i hi
  have i5 := s.low i (h.active (mem_sdiff.mp hi).1)
  obtain ⟨j, hj⟩ : (hood G i ∩ (A \ insert v (hood G v))).Nonempty := card_pos.mp (by omega)
  obtain ⟨ij, hj⟩ := mem_inter.mp hj
  have jj : hood G j ∩ (A \ insert v (hood G v)) ⊆ (A \ insert v (hood G v)).erase j := fun k hk =>
    mem_erase.mpr ⟨fun e => by rw [e, mem_inter, hood_mem, s.m.loop] at hk; exact absurd hk.1 (by simp), (mem_inter.mp hk).2⟩
  have l2 := card_le_card jj
  rw [card_erase_of_mem hj] at l2
  have r2 := rest j hj
  have j5 := s.low j (h.active (mem_sdiff.mp hj).1)
  exact ⟨i, j, m.good s.m h (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (hood_mem.mp ij), by omega, by omega⟩
theorem Side.inner_of (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) (le : A.card ≤ 10)
    (small : (hood G x ∩ A).card ≤ 1) (dy : (hood G y).card = 5) : ∃ i j, Mesh.Good G i j ∧ (hood G i).card = 5 ∧ (hood G j).card = 5 := by
  obtain ⟨a,b,aa,ab,t⟩ := h.pair_shift s q small dy
  have sub : four a b z w ⊆ four x y z w ∪ A := by
    intro u hu
    simp only [four,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> simp [four,aa,ab]
  have no : x ∉ four a b z w := by
    have xa : x ≠ a := fun e => h.away aa (by simp [four,e.symm])
    have xb : x ≠ b := fun e => h.away ab (by simp [four,e.symm])
    simp [four,xa,xb,q.xz,(s.m.distinct q.d).symm]
  obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (t.ring s.m) sub (by simp [four]) no
  have sub' : insert a (insert b U) ⊆ A := insert_subset aa (insert_subset ab ua)
  have na : a ∉ U := fun ha => hu.away ha (by simp [four])
  have nb : b ∉ U := fun hb => hu.away hb (by simp [four])
  have n := card_le_card sub'
  rw [card_insert_of_notMem (by simp [na,s.m.distinct t.a]),card_insert_of_notMem nb] at n
  exact (hu.minimal s t (by omega)).inner s t hu (by omega)
theorem five_edge (s : Surface G) (dx : (hood G x).card = 5) (dy : (hood G y).card = 5) (xy : G x y = true) :
    ∃ i j, Mesh.Good G i j ∧ (hood G i).card = 5 ∧ (hood G j).card = 5 := by
  by_cases g : Mesh.Good G x y
  · exact ⟨x, y, g, dx, dy⟩
  have : ∃ z w, Square G x y z w := by
    have t := mt (fun p => (show Mesh.Good G x y from ⟨xy,p⟩)) g
    push Not at t
    obtain ⟨w,z,wy,zx,xw,yw,xz,yz,wz⟩ := t
    exact ⟨z,w,xy,yz,s.m.rev (Bool.eq_true_of_not_eq_false wz),s.m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨z, w, q⟩ := this
  obtain ⟨A,h⟩ := make_side s (q.ring s.m)
  have h' := h.complement s.m
  have a := h.ten s q dx dy
  have b := h'.ten s q dx dy
  have cnt := card_sdiff_add_card_eq_card h.part
  have bd := card_sdiff_add_card_eq_card (Side.perimeter s q)
  have cap : (support G).card ≤ 24 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [q.size s.m] at bd
  by_cases a1 : (hood G x ∩ A).card ≤ 1
  · exact h.inner_of s q (by omega) a1 dy
  by_cases a2 : (hood G y ∩ A).card ≤ 1
  · have rev : Square G y x w z := ⟨s.m.rev q.a,s.m.rev q.d,s.m.rev q.c,s.m.rev q.b,q.bd,q.ac,q.yw,q.xz⟩
    exact h.swap_side.inner_of s rev (by omega) a2 dx
  have t := h.count_x s q
  have u := h.count_y s q
  exact (h'.not_both s q (by omega) (by omega)).elim
theorem reverse_edges (m : Mesh G) (s t : Finset Vertex) :
    ∑ x ∈ s, (hood G x ∩ t).card = ∑ y ∈ t, (hood G y ∩ s).card := by
  simp only [hood_card]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg Bool.toNat (m.sym x y)
theorem independent_hood (m : Mesh G) (i : Vertex) (none : ∀ a ∈ A, ∀ b ∈ A, G a b = false) :
    2*(hood G i ∩ A).card ≤ (hood G i).card := by
  let X := hood G i ∩ A
  let Y := hood G i \ X
  have subX : X ⊆ hood G i := inter_subset_left
  have subY : Y ⊆ hood G i := sdiff_subset
  have deg (x) (hx : x ∈ X) : (hood G x ∩ Y).card = 2 := by
    have eq : hood G x ∩ Y = hood G x ∩ hood G i := by
      ext j
      simp only [Y,mem_inter,mem_sdiff]
      exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,fun t =>
        Bool.false_ne_true ((none x (mem_inter.mp hx).2 j (mem_inter.mp t).2).symm.trans (hood_mem.mp e.1))⟩⟩
    rw [eq,m.link_reg (subX hx)]
  have cnt (y) (hy : y ∈ Y) : (hood G y ∩ X).card ≤ 2 :=
    (card_le_card (inter_subset_inter (Subset.refl _) subX)).trans_eq (m.link_reg (subY hy))
  have le : X.card*2 ≤ Y.card*2 := by
    have h : (∑ x ∈ X, (hood G x ∩ Y).card) = X.card*2 := (sum_congr rfl deg).trans (by simp)
    rw [←h,reverse_edges m]
    exact (sum_le_sum cnt).trans_eq (by simp)
  have hc := card_sdiff_add_card_eq_card subX
  change Y.card + X.card = _ at hc
  change 2 * X.card ≤ _
  omega
theorem pair_good (s : Surface G) (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x y, Mesh.Good G x y ∧ (hood G x).card = 5 ∧ (hood G y).card = 5 := by
  have m := s.m
  let S := (support G).filter fun i => (hood G i).card = 5
  have sub : S ⊆ support G := filter_subset _ _
  have ds (x) (hx : x ∈ S) : (hood G x).card = 5 := (mem_filter.mp hx).2
  have cap : (support G).card ≤ 24 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have bound : 12 ≤ S.card := by
    have h (i) (hi : i ∈ support G) : 6 ≤ (hood G i).card + (if (hood G i).card = 5 then 1 else 0) :=
      by have := s.low i hi;split <;> omega
    have le := sum_le_sum h
    simp only [sum_const,smul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at le
    change _ ≤ _ + S.card at le
    omega
  by_contra hn
  have none (x) (a : x ∈ S) (y) (b : y ∈ S) : G x y = false :=
    Bool.eq_false_iff.mpr fun e => hn (five_edge s (ds x a) (ds y b) e)
  have sum (x) (a : x ∈ S) : (hood G x ∩ support G).card = 5 := by
    have ht : hood G x ⊆ support G := fun _ u => m.vertex (m.rev (hood_mem.mp u))
    rw [inter_eq_left.mpr ht,ds _ a]
  have eq : (∑ i ∈ support G, (hood G i ∩ S).card) = S.card*5 := by
    rw [reverse_edges m]
    exact (sum_congr rfl sum).trans (by simp)
  have row (i) (_hi : i ∈ support G) :
      2*(hood G i ∩ S).card + (if i ∈ S then 5 else 0) ≤ (hood G i).card := by
    split
    · rename_i u
      have d : hood G i ∩ S = ∅ := eq_empty_of_forall_notMem fun j hj =>
        Bool.false_ne_true ((none i u j (mem_inter.mp hj).2).symm.trans (hood_mem.mp (mem_inter.mp hj).1))
      simp [d,ds _ u]
    · simp only [add_zero];exact independent_hood m i none
  have t := sum_le_sum row
  have f : (support G).filter (· ∈ S) = S :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  simp only [sum_add_distrib,← mul_sum,eq] at t
  rw [← sum_filter,f,sum_const,smul_eq_mul] at t
  omega
end P24.Walk.Layers

namespace P24.Walk
open P24.Hull24 Finset
variable {T : AdjTable} {n : ℕ}
theorem Tri.weight (t : Tri n T) (h : n ≤ 24) : (∑ i ∈ support T, (hood T i).card) + 12 = 6 * (support T).card := by
  rw [sum_support, t.supp, card_lows h]; exact t.sum
theorem good_five (t : Tri n T) (h : n ≤ 24) (no : ∀ i, dgr T i ≠ 4) : ∃ x y, Mesh.Good T x y ∧ dgr T x = 5 ∧ dgr T y = 5 :=
  Layers.pair_good ⟨t.mesh, t.conn, t.sep, fun i hi => by
    have := t.mesh.min i hi; have k := no i; unfold dgr at k; omega⟩ (t.weight h)
theorem Mesh.Good.del (m : Mesh T) {y a : Vertex} (g : Mesh.Good T y a) (four : dgr T y = 4) : ∃ b c d, Del T y a b c d := by
  obtain ⟨c, d, C⟩ := m.contract_of_good g
  have ya := C.edge
  have hcd : hood T y ∩ hood T a = {c, d} := by
    have k := m.adj _ _ ya
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      obtain ⟨-, -, p, q⟩ := C.marker hx
      exact mem_inter.mpr ⟨hood_mem.mpr p, hood_mem.mpr q⟩
    · rw [k, card_pair C.ab]
  have ca : (c ∈ hood T y ∧ c ∈ hood T a) := by rw [← mem_inter, hcd]; simp
  have da : (d ∈ hood T y ∧ d ∈ hood T a) := by rw [← mem_inter, hcd]; simp
  have ay : a ∈ hood T y := hood_mem.mpr ya
  have aa : a ∉ hood T a := by simp [m.loop]
  have s3 : ({a, c, d} : Finset Vertex) ⊆ hood T y := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exacts [ay, ca.1, da.1]
  have c3 : ({a, c, d} : Finset Vertex).card = 3 :=
    card_eq_three.mpr ⟨a, c, d, m.distinct (hood_mem.mp ca.2), m.distinct (hood_mem.mp da.2), C.ab, rfl⟩
  obtain ⟨b, hb⟩ : (hood T y \ {a, c, d}).Nonempty := card_pos.mp (by
    have := card_sdiff_add_card_eq_card s3; unfold dgr at four; omega)
  obtain ⟨by', bo⟩ := mem_sdiff.mp hb
  have bo' := bo
  simp only [mem_insert, mem_singleton, not_or] at bo'
  have eq : hood T y = {a, b, c, d} := by
    have : ({a, b, c, d} : Finset Vertex) = insert b {a, c, d} := by ext x; simp; tauto
    rw [this]
    refine (eq_of_subset_of_card_le (insert_subset by' s3) ?_).symm
    rw [card_insert_of_notMem bo, c3]; exact four.le
  have ab : T a b = false := by
    by_contra k
    have : b ∈ hood T y ∩ hood T a := mem_inter.mpr ⟨by', by simpa using k⟩
    rw [hcd] at this; simp only [mem_insert, mem_singleton] at this
    exact this.elim bo'.2.1 bo'.2.2
  -- in the link of `y`, the vertices c and d see a and b
  have side (p q : Vertex) (e : ({c, d} : Finset Vertex) = {p, q}) (pq : T p q = false) (hp : p ∈ hood T y) : T b p = true := by
    have k := m.link_reg hp
    have e2 : hood T y = {a, b, p, q} := by
      rw [eq]; change insert a (insert b {c, d}) = insert a (insert b {p, q}); rw [e]
    have : hood T p ∩ hood T y ⊆ {a, b} := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      rw [e2] at h2; simp only [mem_insert, mem_singleton] at h2 ⊢
      rcases h2 with h | h | rfl | rfl
      · exact .inl h
      · exact .inr h
      · rw [hood_mem, m.loop] at h1; exact absurd h1 (by simp)
      · rw [hood_mem, pq] at h1; exact absurd h1 (by simp)
    have := eq_of_subset_of_card_le this (by rw [k]; exact card_le_two)
    have hb : b ∈ hood T p ∩ hood T y := by rw [this]; simp
    exact m.rev (hood_mem.mp (mem_inter.mp hb).1)
  have cdn : T c d = false := C.nonedge
  have bc := side c d rfl cdn ca.1
  have bd := side d c (pair_comm _ _) ((m.sym _ _).trans cdn) da.1
  refine ⟨b, c, d, eq, four, Ne.symm bo'.1, C.ab, ab, cdn, ?_⟩
  ext x
  simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra k
    push Not at k
    have yx : T y x = false := by
      by_contra t
      have : x ∈ hood T y := by simpa using t
      rw [eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | h | h
      · rw [m.loop] at h1; exact absurd h1 (by simp)
      · rw [m.loop] at h2; exact absurd h2 (by simp)
      · exact k.1 h
      · exact k.2.1 h
    have := g.2 b x bo'.1 k.2.2 (hood_mem.mp by') ab yx h1
    rw [this] at h2; exact absurd h2 (by simp)
  · rintro (rfl | rfl | rfl)
    · exact ⟨hood_mem.mp ca.2, bc⟩
    · exact ⟨hood_mem.mp da.2, bd⟩
    · exact ⟨m.rev ya, m.rev (hood_mem.mp by')⟩
theorem del_exists (t : Tri n T) (h6 : 6 < n) (h : n ≤ 24) {y : Vertex} (four : dgr T y = 4) : ∃ a b c d, Del T y a b c d := by
  by_contra no
  have bad (i) (_ : T y i = true) : ¬Mesh.Good T y i := fun g => no ⟨i, Mesh.Good.del t.mesh g four⟩
  have f4 : (hood T y).card = 4 := four
  obtain ⟨i, hi⟩ : (hood T y).Nonempty := card_pos.mp (by omega)
  have yi := hood_mem.mp hi
  have : ∃ z w, Square T y i z w := by
    have q := mt (fun p => (show Mesh.Good T y i from ⟨yi,p⟩)) (bad i yi)
    push Not at q
    obtain ⟨w,z,wy,zx,xw,yw,xz,yz,wz⟩ := q
    exact ⟨z,w,yi,yz,t.mesh.rev (Bool.eq_true_of_not_eq_false wz),t.mesh.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨z, w, q⟩ := this
  obtain ⟨a, b, r, ya, wa, by', bw⟩ := q.spoke t.mesh t.conn t.sep (by omega) bad
  have := orbit_six t.mesh t.conn q r ya wa by' bw f4.le
  rw [t.supp, card_lows h] at this; omega
end P24.Walk
