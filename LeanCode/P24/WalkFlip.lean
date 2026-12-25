import P24.WalkSep3
/-! # A flip gives a triangulation -/
namespace P24.Walk
open Finset Hull24
section
variable {T : AdjTable} {y z p q : Vertex} (F : FlipAt T y z p q)
include F
theorem FlipAt.sym' (a b : Vertex) : flpT T y z p q a b = flpT T y z p q b a := by
  rw [Bool.eq_iff_iff, F.iff, F.iff, F.m.sym a b]; unfold Two; tauto
theorem FlipAt.loop' (a : Vertex) : flpT T y z p q a a = false := by
  rw [Bool.eq_false_iff]; intro h
  rcases F.iff.mp h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [F.m.loop] at h; exact absurd h.1 (by simp)
  · exact F.ne (h1.symm.trans h2)
  · exact F.ne (h2.symm.trans h1)
/-- rows of the new graph -/
theorem FlipAt.row_y : hood (flpT T y z p q) y = (hood T y).erase z := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  ext w; rw [hood_mem, F.iff, mem_erase, hood_mem]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [⟨fun e => k (.inl ⟨rfl, e⟩), h⟩, absurd h n1, absurd h n2]
  · rintro ⟨h1, h2⟩; exact .inl ⟨h2, by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [h1 h, n5 h]⟩
theorem FlipAt.row_z : hood (flpT T y z p q) z = (hood T z).erase y := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  ext w; rw [hood_mem, F.iff, mem_erase, hood_mem]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [⟨fun e => k (.inr ⟨rfl, e⟩), h⟩, absurd h n3, absurd h n4]
  · rintro ⟨h1, h2⟩; exact .inl ⟨h2, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [n5 h.symm, h1 h]⟩
theorem FlipAt.row_p : hood (flpT T y z p q) p = insert q (hood T p) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  ext w; rw [hood_mem, F.iff, mem_insert, hood_mem]
  constructor
  · rintro (⟨h, k⟩ | ⟨-, h⟩ | ⟨h, -⟩)
    exacts [.inr h, .inl h, absurd h F.ne]
  · rintro (h | h)
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inl ⟨h, by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [n1 h.symm, n3 h.symm]⟩
theorem FlipAt.row_q : hood (flpT T y z p q) q = insert p (hood T q) := by
  have := F.swap.row_p
  rwa [show flpT T y z q p = flpT T y z p q from funext fun a => funext fun b => F.iff_swap a b] at this
theorem FlipAt.full' (hy : 5 ≤ dgr T y) (hz : 5 ≤ dgr T z) : support (flpT T y z p q) = univ ∧ ∀ i, 4 ≤ (hood (flpT T y z p q) i).card := by
  have low (i : Vertex) : 4 ≤ (hood T i).card := F.m.min i (by rw [F.full]; simp)
  have h (i : Vertex) : 4 ≤ (hood (flpT T y z p q) i).card := by
    unfold dgr at hy hz
    by_cases h1 : i = y
    · rw [h1, F.row_y, card_erase_of_mem (hood_mem.mpr F.yz)]; omega
    by_cases h2 : i = z
    · rw [h2, F.row_z, card_erase_of_mem (hood_mem.mpr (F.m.rev F.yz))]; omega
    by_cases h3 : i = p
    · rw [h3, F.row_p]; exact (low p).trans (card_le_card (subset_insert _ _))
    by_cases h4 : i = q
    · rw [h4, F.row_q]; exact (low q).trans (card_le_card (subset_insert _ _))
    · rw [F.hood_ne h1 h2 h3 h4]; exact low i
  refine ⟨eq_univ_of_forall fun i => ?_, h⟩
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (hood (flpT T y z p q) i).card by have := h i; omega)
  exact mem_support.mpr ⟨j, hood_mem.mp hj⟩
theorem FlipAt.conn' : Linked (flpT T y z p q) univ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  have R1 {a b : Vertex} (h : T a b = true) (h' : ¬Two y z a b) : flpT T y z p q a b = true := F.iff.mpr (.inl ⟨h, h'⟩)
  intro P cl i _ pi j _
  refine F.conn P (fun a b _ _ e k => ?_) i (mem_univ _) pi j (mem_univ _)
  by_cases t : Two y z a b
  · have s1 : flpT T y z p q y p = true := R1 F.nb.1.1 (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [n3 h.symm, n5 h])
    have s2 : flpT T y z p q z p = true := R1 F.nb.1.2 (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [n5 h.symm, n1 h.symm])
    rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cl p b (mem_univ _) (mem_univ _) (by rw [F.sym']; exact s2) (cl a p (mem_univ _) (mem_univ _) s1 k)
    · exact cl p b (mem_univ _) (mem_univ _) (by rw [F.sym']; exact s1) (cl a p (mem_univ _) (mem_univ _) s2 k)
  · exact cl a b (mem_univ _) (mem_univ _) (R1 e t) k
/-- common neighbours of adjacent vertices -/
theorem FlipAt.adj' (i j : Vertex) (e : flpT T y z p q i j = true) : (hood (flpT T y z p q) i ∩ hood (flpT T y z p q) j).card = 2 := by
  have m := F.m
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  obtain ⟨⟨yp, zp⟩, yq, zq⟩ := F.nb
  -- the new edge
  have new : hood (flpT T y z p q) p ∩ hood (flpT T y z p q) q = {y, z} := by
    rw [F.row_p, F.row_q, ← F.opp]
    ext w; simp only [mem_inter, mem_insert, hood_mem]
    constructor
    · rintro ⟨rfl | h1, h2 | h2⟩
      · exact absurd h2.symm F.ne
      · rw [m.loop] at h2; exact absurd h2 (by simp)
      · rw [h2, m.loop] at h1; exact absurd h1 (by simp)
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨.inr h1, .inr h2⟩
  -- an edge between an end of the old and an end of the new edge: `x ∈ {y, z}`, `x'` the other one, `a ∈ {p, q}`, `b` the other one
  have side (x x' a b : Vertex) (hx : (x = y ∧ x' = z) ∨ (x = z ∧ x' = y)) (ha : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) :
      (hood (flpT T y z p q) x ∩ hood (flpT T y z p q) a).card = 2 := by
    have r1 : hood (flpT T y z p q) x = (hood T x).erase x' := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.row_y, F.row_z]
    have r2 : hood (flpT T y z p q) a = insert b (hood T a) := by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.row_p, F.row_q]
    have xa : T x a = true := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have xb : T x b = true := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have x'a : T a x' = true := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact m.rev (by assumption)
    have xx' : T x x' = true := by rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.yz, m.rev F.yz]
    have ab : T a b = false := by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.pq, (m.sym _ _).trans F.pq]
    have bx' : b ≠ x' := fun e => by rw [e, x'a] at ab; exact absurd ab (by simp)
    have : hood (flpT T y z p q) x ∩ hood (flpT T y z p q) a = insert b ((hood T x ∩ hood T a).erase x') := by
      rw [r1, r2]; ext w; simp only [mem_inter, mem_insert, mem_erase, hood_mem]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3 | h3⟩; exacts [.inl h3, .inr ⟨h1, h2, h3⟩]
      · rintro (rfl | ⟨h1, h2, h3⟩); exacts [⟨⟨bx', xb⟩, .inl rfl⟩, ⟨⟨h1, h2⟩, .inr h3⟩]
    rw [this, card_insert_of_notMem (by simp [ab]), card_erase_of_mem (by simp [xx', x'a]), m.adj x a xa]
  rcases F.iff.mp e with ⟨h, t⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- old edges
    by_cases hi : (i = y ∨ i = z) ∧ (j = p ∨ j = q)
    · obtain ⟨h1, h2⟩ := hi
      exact side i (if i = y then z else y) j (if j = p then q else p)
        (by rcases h1 with rfl | rfl; exacts [.inl ⟨rfl, by simp⟩, .inr ⟨rfl, by simp [n5.symm]⟩])
        (by rcases h2 with rfl | rfl; exacts [.inl ⟨rfl, by simp⟩, .inr ⟨rfl, by simp [F.ne.symm]⟩])
    by_cases hj : (j = y ∨ j = z) ∧ (i = p ∨ i = q)
    · obtain ⟨h1, h2⟩ := hj
      rw [inter_comm]
      exact side j (if j = y then z else y) i (if i = p then q else p)
        (by rcases h1 with rfl | rfl; exacts [.inl ⟨rfl, by simp⟩, .inr ⟨rfl, by simp [n5.symm]⟩])
        (by rcases h2 with rfl | rfl; exacts [.inl ⟨rfl, by simp⟩, .inr ⟨rfl, by simp [F.ne.symm]⟩])
    rw [← m.adj i j h]; congr 1
    ext w
    rw [mem_inter, mem_inter, hood_mem, hood_mem, hood_mem, hood_mem, F.iff, F.iff]
    constructor
    · rintro ⟨⟨h1, -⟩ | h1, ⟨h2, -⟩ | h2⟩
      · exact ⟨h1, h2⟩
      · exfalso
        have : j = p ∨ j = q := by rcases h2 with h | h; exacts [.inl h.1, .inr h.1]
        have k : i = y ∨ i = z := by
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact F.four (m.rev h) (m.rev h1)
          · exact F.four (m.rev h1) (m.rev h)
        exact hi ⟨k, this⟩
      · exfalso
        have : i = p ∨ i = q := by rcases h1 with h | h; exacts [.inl h.1, .inr h.1]
        have k : j = y ∨ j = z := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact F.four h (m.rev h2)
          · exact F.four (m.rev h2) h
        exact hj ⟨k, this⟩
      · exfalso
        have : i = j := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> first | rfl | exact absurd h2 F.ne | exact absurd h2.symm F.ne
        exact m.distinct h this
    · rintro ⟨h1, h2⟩
      refine ⟨.inl ⟨h1, fun t1 => ?_⟩, .inl ⟨h2, fun t2 => ?_⟩⟩
      · have k1 : i = y ∨ i = z := by rcases t1 with h | h; exacts [.inl h.1, .inr h.1]
        have k2 : j = p ∨ j = q := by
          rcases t1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.third h (m.rev h2), F.third (m.rev h2) h]
        exact hi ⟨k1, k2⟩
      · have k1 : j = y ∨ j = z := by rcases t2 with h | h; exacts [.inl h.1, .inr h.1]
        have k2 : i = p ∨ i = q := by
          rcases t2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.third (m.rev h) (m.rev h1), F.third (m.rev h1) (m.rev h)]
        exact hj ⟨k1, k2⟩
  · rw [new, card_pair n5]
  · rw [inter_comm, new, card_pair n5]
theorem FlipAt.link' (i : Vertex) : Linked (flpT T y z p q) (hood (flpT T y z p q) i) := by
  have m := F.m
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  obtain ⟨⟨yp, zp⟩, yq, zq⟩ := F.nb
  have R1 {a b : Vertex} (h : T a b = true) (h' : ¬Two y z a b) : flpT T y z p q a b = true := F.iff.mpr (.inl ⟨h, h'⟩)
  -- the ends of the old edge
  have old (x x' : Vertex) (hx : (x = y ∧ x' = z) ∨ (x = z ∧ x' = y)) (r1 : hood (flpT T y z p q) x = (hood T x).erase x') (xx' : T x x' = true) :
      Linked (flpT T y z p q) (hood (flpT T y z p q) x) := by
    rw [r1]
    intro P cl
    refine m.erase_linked (m.link x) (fun _ h => m.link_reg h) (hood_mem.mpr xx') P (fun a b ha hb e k => cl a b ha hb (R1 e ?_) k)
    have h1 := (mem_erase.mp ha).1; have h2 := (mem_erase.mp hb).1
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> first | exact h1 h | exact h2 h'
  -- the ends of the new edge
  have new (a b : Vertex) (r2 : hood (flpT T y z p q) a = insert b (hood T a)) (ay : T a y = true) (az : T a z = true)
      (by' : flpT T y z p q y b = true) (bz : flpT T y z p q z b = true) : Linked (flpT T y z p q) (hood (flpT T y z p q) a) := by
    rw [r2]
    intro P cl i hi pi j hj
    have mem {v : Vertex} (h : T a v = true) : v ∈ insert b (hood T a) := mem_insert.mpr (.inr (hood_mem.mpr h))
    have mb : b ∈ insert b (hood T a) := mem_insert_self _ _
    have eb : (P y ↔ P b) ∧ (P z ↔ P b) :=
      ⟨⟨cl _ _ (mem ay) mb by', cl _ _ mb (mem ay) (by rw [F.sym']; exact by')⟩, ⟨cl _ _ (mem az) mb bz, cl _ _ mb (mem az) (by rw [F.sym']; exact bz)⟩⟩
    have old := m.link a P (by
      intro u v hu hv e k
      by_cases t : Two y z u v
      · rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact eb.2.mpr (eb.1.mp k)
        · exact eb.1.mpr (eb.2.mp k)
      · exact cl u v (mem (hood_mem.mp hu)) (mem (hood_mem.mp hv)) (R1 e t) k)
    have py : P y := by
      rcases mem_insert.mp hi with rfl | h
      · exact eb.1.mpr pi
      · exact old i h pi y (hood_mem.mpr ay)
    rcases mem_insert.mp hj with rfl | h
    · exact eb.1.mp py
    · exact old y (hood_mem.mpr ay) py j h
  have eyp : flpT T y z p q y p = true := R1 yp (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [n3 h.symm, n5 h])
  have eyq : flpT T y z p q y q = true := R1 yq (by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [n4 h.symm, n5 h])
  have ezp : flpT T y z p q z p = true := R1 zp (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [n5 h.symm, n1 h.symm])
  have ezq : flpT T y z p q z q = true := R1 zq (by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [n5 h.symm, n2 h.symm])
  by_cases h1 : i = y
  · rw [h1]; exact old y z (.inl ⟨rfl, rfl⟩) F.row_y F.yz
  by_cases h2 : i = z
  · rw [h2]; exact old z y (.inr ⟨rfl, rfl⟩) F.row_z (m.rev F.yz)
  by_cases h3 : i = p
  · rw [h3]; exact new p q F.row_p (m.rev yp) (m.rev zp) eyq ezq
  by_cases h4 : i = q
  · rw [h4]; exact new q p F.row_q (m.rev yq) (m.rev zq) eyp ezp
  rw [F.hood_ne h1 h2 h3 h4]
  intro P cl
  refine m.link i P fun a b ha hb e k => cl a b ha hb (R1 e fun t => ?_) k
  have : i = p ∨ i = q := by
    rw [hood_mem] at ha hb
    rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.third (m.rev ha) (m.rev hb), F.third (m.rev hb) (m.rev ha)]
  exact this.elim h3 h4
theorem FlipAt.mesh' (hy : 5 ≤ dgr T y) (hz : 5 ≤ dgr T z) : Mesh (flpT T y z p q) :=
  ⟨F.sym', F.loop', fun i _ => (F.full' hy hz).2 i, F.adj', F.link'⟩
theorem FlipAt.dgr' : dgr (flpT T y z p q) y + 1 = dgr T y ∧ dgr (flpT T y z p q) z + 1 = dgr T z ∧ dgr (flpT T y z p q) p = dgr T p + 1 ∧
    dgr (flpT T y z p q) q = dgr T q + 1 ∧ ∀ i, i ≠ y → i ≠ z → i ≠ p → i ≠ q → dgr (flpT T y z p q) i = dgr T i := by
  have hy : z ∈ hood T y := hood_mem.mpr F.yz
  have hz : y ∈ hood T z := hood_mem.mpr (F.m.rev F.yz)
  refine ⟨?_, ?_, ?_, ?_, fun i h1 h2 h3 h4 => ?_⟩ <;> unfold dgr
  · rw [F.row_y, card_erase_of_mem hy]; have := card_pos.mpr ⟨_, hy⟩; omega
  · rw [F.row_z, card_erase_of_mem hz]; have := card_pos.mpr ⟨_, hz⟩; omega
  · rw [F.row_p, card_insert_of_notMem (by simp [F.pq])]
  · rw [F.row_q, card_insert_of_notMem (by simp [F.m.sym q p, F.pq])]
  · rw [F.hood_ne h1 h2 h3 h4]
/-- the flip back -/
theorem FlipAt.back : flpT (flpT T y z p q) p q y z = T := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  funext a b
  rw [Bool.eq_iff_iff, flp_iff n1.symm n3.symm n2.symm n4.symm, F.iff]
  constructor
  · rintro (⟨⟨h, -⟩ | h, k⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, absurd h k, F.yz, F.m.rev F.yz]
  · intro h
    by_cases t : Two y z a b
    · exact .inr t
    · refine .inl ⟨.inl ⟨h, t⟩, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [F.pq] at h; exact absurd h (by simp)
      · rw [F.m.sym, F.pq] at h; exact absurd h (by simp)
/-- the common neighbours of the new edge -/
theorem FlipAt.com' : hood (flpT T y z p q) p ∩ hood (flpT T y z p q) q = {y, z} := by
  have e : flpT T y z p q p q = true := F.iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  refine (eq_of_subset_of_card_le ?_ (by rw [F.adj' p q e, card_pair n5])).symm
  intro w hw
  have h : w ∈ hood T p ∩ hood T q := by rw [F.opp]; exact hw
  rw [mem_inter, hood_mem, hood_mem] at h
  rw [F.row_p, F.row_q, mem_inter, mem_insert, mem_insert]
  exact ⟨.inr (hood_mem.mpr h.1), .inr (hood_mem.mpr h.2)⟩
end
end P24.Walk
