import P24.WalkMove
/-! # Degrees and neighbour matrix after a move -/
namespace P24.Walk
open Finset Hull24
section
variable {G : AdjTable} {n a b u c d e : Vertex} {X m C Y : Finset Vertex}

theorem shl_lane (k : ℕ) (n : Vertex) : k <<< (n.val <<< 5) = lv fun i => if i = n then k else 0 := by
  unfold lv pl
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, eV]
  rw [shl5, Nat.shiftLeft_eq]
theorem spr_lane (C : Finset Vertex) : T24.spr (wd C) = lv fun i => if i ∈ C then 1 else 0 := by rw [spr_wd, ls_eq]
theorem lv_sub {f g : Vertex → ℕ} (h : ∀ i, g i ≤ f i) : lv f - lv g = lv fun i => f i - g i := pl_sub 32 eV h
theorem Off.zero (h : Off G n) : hood G n = ∅ := by ext j; simp [h.off]
theorem Off.deg (h : Off G n) : dgr G n = 0 := by unfold dgr; rw [h.zero]; rfl

theorem insT_deg (h : Off G n) (ab : G a b = true) (aC : a ∉ C) (bC : b ∉ C) (nC : n ∉ C) (i : Vertex) :
    dgr (insT G n a b ({a, b} ∪ C)) i = if i = n then 2 + C.card else dgr G i + if i ∈ C then 1 else 0 := by
  have ne : a ≠ b := fun e => by rw [e, h.loop] at ab; exact Bool.false_ne_true ab
  have na := h.ne ab
  have ba : G b a = true := (h.sym _ _).trans ab
  have nX : n ∉ ({a, b} : Finset Vertex) ∪ C := by simp [nC, na.1.symm, na.2.symm]
  unfold dgr
  split
  · rename_i e; subst e
    rw [insT_new, card_union_of_disjoint (by simp [aC, bC]), card_pair ne]
  rename_i e
  have ni : n ∉ hood G i := by simp [h.off']
  rw [insT_hood h e nX]
  by_cases ia : i = a
  · subst ia
    simp only [if_true, mem_union, mem_insert, true_or, aC, if_false, add_zero]
    rw [card_union_of_disjoint (by simp [ni]), card_singleton, card_erase_add_one (hood_mem.mpr ab)]
  by_cases ib : i = b
  · subst ib
    simp only [ia, if_true, mem_union, mem_insert, mem_singleton, or_true, true_or, bC, if_false, add_zero]
    rw [card_union_of_disjoint (by simp [ni]), card_singleton, card_erase_add_one (hood_mem.mpr ba)]
  simp only [ia, ib, if_false, mem_union, mem_insert, mem_singleton, false_or]
  by_cases iC : i ∈ C
  · simp only [iC, if_true]; rw [card_union_of_disjoint (by simp [ni]), card_singleton]
  · simp [iC]
theorem insD_word (h : Off G n) (ab : G a b = true) (aC : a ∉ C) (bC : b ∉ C) (nC : n ∉ C) (c2 : C.card = 2) :
    T24.insD (dw G) n.val (wd C) = dw (insT G n a b ({a, b} ∪ C)) := by
  change (dw G + T24.spr (wd C)) + 4 <<< (n.val <<< 5) = _
  rw [spr_lane, shl_lane, dw, lv_add, lv_add]
  refine lv_congr fun i => ?_
  rw [insT_deg h ab aC bC nC, c2]
  by_cases e : i = n
  · subst e; simp [h.deg, nC]
  · simp [e]

theorem splT_deg (h : Off G n) (un : u ≠ n) (sm : m ⊆ hood G u) (Ym : Disjoint Y m) (uY : u ∉ Y) (nY : n ∉ Y) (i : Vertex) :
    dgr (splT G n u (insert u (Y ∪ m)) m) i = if i = n then 1 + Y.card + m.card else if i = u then dgr G u - m.card + 1 else dgr G i + if i ∈ Y then 1 else 0 := by
  have um : u ∉ m := fun e => by have := hood_mem.mp (sm e); rw [h.loop] at this; exact Bool.false_ne_true this
  have nm : n ∉ m := fun e => by have := hood_mem.mp (sm e); rw [h.off'] at this; exact Bool.false_ne_true this
  have nX : n ∉ insert u (Y ∪ m) := by simp [un.symm, nY, nm]
  unfold dgr
  split
  · rename_i e; subst e
    rw [splT_new, card_insert_of_notMem (by simp [uY, um]), card_union_of_disjoint Ym]; ring
  rename_i e
  have ni : n ∉ hood G i := by simp [h.off']
  rw [splT_hood h e nX]
  by_cases iu : i = u
  · subst iu
    simp only [if_true, um, if_false, sdiff_empty, mem_insert, true_or]
    rw [card_union_of_disjoint (by simp [ni]), card_singleton, card_sdiff_of_subset sm]
  simp only [iu, if_false, sdiff_empty, mem_insert, mem_union, false_or]
  by_cases im : i ∈ m
  · have iY : i ∉ Y := fun e => disjoint_left.mp Ym e im
    have ui : u ∈ hood G i := hood_mem.mpr ((h.sym _ _).trans (hood_mem.mp (sm im)))
    simp only [im, if_true, or_true, iY, if_false, add_zero]
    rw [card_union_of_disjoint (by simp [ni]), card_singleton, sdiff_singleton_eq_erase, card_erase_add_one ui]
  · by_cases iY : i ∈ Y
    · simp only [im, iY, if_true, if_false, sdiff_empty, true_or]
      rw [card_union_of_disjoint (by simp [ni]), card_singleton]
    · simp [im, iY]
theorem splD_word (h : Off G n) (un : u ≠ n) (sm : m ⊆ hood G u) (Ym : Disjoint Y m) (uY : u ∉ Y) (nY : n ∉ Y)
    (c1 : Y.card = 2) (c2 : m.card = 2) (du : 2 ≤ dgr G u) :
    T24.splD (dw G) n.val u.val (wd Y) = dw (splT G n u (insert u (Y ∪ m)) m) := by
  change ((dw G - 1 <<< (u.val <<< 5)) + T24.spr (wd Y)) + 5 <<< (n.val <<< 5) = _
  rw [spr_lane, shl_lane, shl_lane, dw, lv_sub, lv_add, lv_add]
  · refine lv_congr fun i => ?_
    rw [splT_deg h un sm Ym uY nY, c1, c2]
    by_cases e : i = n
    · subst e; simp [h.deg, nY, un.symm]
    · by_cases iu : i = u
      · subst iu; simp only [if_true, uY, if_false, e, add_zero]; omega
      · simp [e, iu]
  · intro i; split
    · rename_i e; subst e; omega
    · exact Nat.zero_le _

theorem flpT_deg (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) (ce : G c e = true) (ab : G a b = false) (ne : a ≠ b)
    (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (i : Vertex) :
    dgr (flpT G c e a b) i = if i = c ∨ i = e then dgr G i - 1 else if i = a ∨ i = b then dgr G i + 1 else dgr G i := by
  have ne' : c ≠ e := fun k => by rw [k, loop] at ce; exact Bool.false_ne_true ce
  have ec : G e c = true := (sym _ _).trans ce
  have ba : G b a = false := (sym _ _).trans ab
  unfold dgr
  rw [flpT_hood sym ce ab]
  by_cases h1 : i = c
  · subst h1
    simp only [ne', if_true, if_false, union_empty, ac.symm, bc.symm, true_or]
    rw [sdiff_singleton_eq_erase, card_erase_of_mem (hood_mem.mpr ce)]
  by_cases h2 : i = e
  · subst h2
    simp only [h1, if_true, if_false, union_empty, empty_union, ae.symm, be.symm, or_true]
    rw [sdiff_singleton_eq_erase, card_erase_of_mem (hood_mem.mpr ec)]
  by_cases h3 : i = a
  · subst h3
    simp only [h1, h2, ne, if_true, if_false, union_empty, sdiff_empty, or_false, true_or]
    rw [card_union_of_disjoint (by simp [ab]), card_singleton]
  by_cases h4 : i = b
  · subst h4
    simp only [h1, h2, h3, if_true, if_false, union_empty, empty_union, sdiff_empty, or_false, or_true]
    rw [card_union_of_disjoint (by simp [ba]), card_singleton]
  simp [h1, h2, h3, h4]
theorem flpD_word (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) (ce : G c e = true) (ab : G a b = false) (ne : a ≠ b)
    (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) :
    T24.flpD (dw G) c.val e.val (wd {a, b}) = dw (flpT G c e a b) := by
  change (dw G - (1 <<< (c.val <<< 5) + 1 <<< (e.val <<< 5))) + T24.spr (wd {a, b}) = _
  have ne' : c ≠ e := fun k => by rw [k, loop] at ce; exact Bool.false_ne_true ce
  have dc : 0 < dgr G c := card_pos.mpr ⟨e, hood_mem.mpr ce⟩
  have de : 0 < dgr G e := card_pos.mpr ⟨c, hood_mem.mpr ((sym _ _).trans ce)⟩
  rw [spr_lane, shl_lane, shl_lane, lv_add, dw, lv_sub, lv_add]
  · refine lv_congr fun i => ?_
    rw [flpT_deg sym loop ce ab ne ac ae bc be]
    by_cases h1 : i = c
    · subst h1; simp [ne', ac.symm, bc.symm]
    by_cases h2 : i = e
    · subst h2; simp [h1, ae.symm, be.symm]
    simp [h1, h2]; split <;> rfl
  · intro i
    by_cases h1 : i = c
    · subst h1; simp only [if_true, ne', if_false]; omega
    · by_cases h2 : i = e
      · subst h2; simp only [h1, if_true, if_false]; omega
      · simp [h1, h2]

/-! ### The neighbour matrix after a move -/
theorem sum4 (f : Vertex → ℕ) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    ∑ v ∈ ({a, b, c, d} : Finset Vertex), f v = (f a + f b) + (f c + f d) := by
  rw [sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]), sum_pair h6]; ring
theorem tm4_word (h : ∀ i, dgr G i ≤ 7) (a b c d : Vertex) :
    T24.tm4 (word G) (dw G) a.val b.val c.val d.val = (tm G a + tm G b) + (tm G c + tm G d) := by
  change (T24.tm _ _ _ + T24.tm _ _ _) + (T24.tm _ _ _ + T24.tm _ _ _) = _
  simp only [tm_word G h]
/-- insertion: the state of the program after the move -/
theorem ins_state (h : Off G n) (ab : G a b = true) (cd : c ≠ d) (com : hood G a ∩ hood G b = {c, d}) (hG : ∀ i, dgr G i ≤ 7)
    (hH : ∀ i, dgr (insT G n a b ({a, b} ∪ {c, d})) i ≤ 7) :
    T24.insA (word G) n.val a.val b.val (wd ({a, b} ∪ {c, d})) = word (insT G n a b ({a, b} ∪ {c, d})) ∧
    T24.insD (dw G) n.val (wd {c, d}) = dw (insT G n a b ({a, b} ∪ {c, d})) ∧
    T24.upd4 (nb G) (word G) (dw G) n.val a.val b.val c.val d.val (word (insT G n a b ({a, b} ∪ {c, d}))) (dw (insT G n a b ({a, b} ∪ {c, d})))
      = nb (insT G n a b ({a, b} ∪ {c, d})) := by
  have hc : G a c = true ∧ G b c = true := by
    have : c ∈ hood G a ∩ hood G b := by rw [com]; simp
    simpa using this
  have hd : G a d = true ∧ G b d = true := by
    have : d ∈ hood G a ∩ hood G b := by rw [com]; simp
    simpa using this
  have ne {i j} (e : G i j = true) : i ≠ j := fun k => by rw [k, h.loop] at e; exact Bool.false_ne_true e
  have aC : a ∉ ({c, d} : Finset Vertex) := by simp [ne hc.1, ne hd.1]
  have bC : b ∉ ({c, d} : Finset Vertex) := by simp [ne hc.2, ne hd.2]
  have nC : n ∉ ({c, d} : Finset Vertex) := by simp [(h.ne hc.1).2.symm, (h.ne hd.1).2.symm]
  have nX : n ∉ ({a, b} : Finset Vertex) ∪ {c, d} := by simp [(h.ne ab).1.symm, (h.ne ab).2.symm, (h.ne hc.1).2.symm, (h.ne hd.1).2.symm]
  refine ⟨insA_word h ab nX, insD_word h ab aC bC nC (card_pair cd), ?_⟩
  set H := insT G n a b ({a, b} ∪ {c, d}) with hH'
  change ((nb G + T24.tm (word H) (dw H) n.val) + T24.tm4 (word H) (dw H) _ _ _ _) - T24.tm4 (word G) (dw G) _ _ _ _ = _
  rw [tm4_word hH, tm4_word hG, tm_word H hH, nb_update G H (insert n {a, b, c, d})]
  · have nin : n ∉ ({a, b, c, d} : Finset Vertex) := by simp at nX ⊢; tauto
    rw [sum_insert nin, sum_insert nin, sum4 _ (ne ab) (ne hc.1) (ne hd.1) (ne hc.2) (ne hd.2) cd,
      sum4 _ (ne ab) (ne hc.1) (ne hd.1) (ne hc.2) (ne hd.2) cd, tm_empty G n h.zero, zero_add]; ring_nf
  · intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    rw [hH', insT_hood h hv.1 nX]
    simp [hv]
/-- split: the state of the program after the move -/
theorem spl_state (h : Off G n) (un : u ≠ n) {p q : Vertex} (ac : a ≠ c) (pq : p ≠ q) (ua : G u a = true) (uc : G u c = true) (up : G u p = true) (uq : G u q = true)
    (ap : a ≠ p) (aq : a ≠ q) (cp : c ≠ p) (cq : c ≠ q) (hG : ∀ i, dgr G i ≤ 7) (hH : ∀ i, dgr (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q}) i ≤ 7) :
    T24.splA (word G) n.val u.val (wd (insert u ({a, c} ∪ {p, q}))) (wd {p, q}) = word (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q}) ∧
    T24.splD (dw G) n.val u.val (wd {a, c}) = dw (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q}) ∧
    T24.upd5 (nb G) (word G) (dw G) n.val u.val a.val c.val p.val q.val (word (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q}))
      (dw (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q})) = nb (splT G n u (insert u ({a, c} ∪ {p, q})) {p, q}) := by
  have ne {i j} (e : G i j = true) : i ≠ j := fun k => by rw [k, h.loop] at e; exact Bool.false_ne_true e
  have sm : ({p, q} : Finset Vertex) ⊆ hood G u := by intro x; simp only [mem_insert, mem_singleton, hood_mem]; rintro (rfl|rfl) <;> assumption
  have na := (h.ne ua).2; have nc := (h.ne uc).2; have np := (h.ne up).2; have nq := (h.ne uq).2
  have nX : n ∉ insert u (({a, c} : Finset Vertex) ∪ {p, q}) := by simp [un.symm, na.symm, nc.symm, np.symm, nq.symm]
  have dj : Disjoint ({a, c} : Finset Vertex) {p, q} := by simp [ap, aq, cp, cq, ap.symm, aq.symm, cp.symm, cq.symm]
  have uY : u ∉ ({a, c} : Finset Vertex) := by simp [ne ua, ne uc]
  have nY : n ∉ ({a, c} : Finset Vertex) := by simp [na.symm, nc.symm]
  have du : 2 ≤ dgr G u := (card_pair pq).symm.le.trans (card_le_card sm)
  refine ⟨splA_word h nX sm, splD_word h un sm dj uY nY (card_pair ac) (card_pair pq) du, ?_⟩
  set H := splT G n u (insert u ({a, c} ∪ {p, q})) {p, q} with hH'
  change (((nb G + T24.tm (word H) (dw H) n.val) + T24.tm (word H) (dw H) u.val) + T24.tm4 (word H) (dw H) _ _ _ _) - (T24.tm (word G) (dw G) u.val + T24.tm4 (word G) (dw G) _ _ _ _) = _
  rw [tm4_word hH, tm4_word hG, tm_word H hH, tm_word H hH, tm_word G hG, nb_update G H (insert n (insert u {a, c, p, q}))]
  · have nin : n ∉ insert u ({a, c, p, q} : Finset Vertex) := by simp at nX ⊢; tauto
    have uin : u ∉ ({a, c, p, q} : Finset Vertex) := by simp [ne ua, ne uc, ne up, ne uq]
    rw [sum_insert nin, sum_insert nin, sum_insert uin, sum_insert uin, sum4 _ ac ap aq cp cq pq, sum4 _ ac ap aq cp cq pq, tm_empty G n h.zero, zero_add]; ring_nf
  · intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    rw [hH', splT_hood h hv.1 nX]
    simp [hv]
/-- flip: the state of the program after the move -/
theorem flp_state (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) (ce : G c e = true) (ab : G a b = false) (ne : a ≠ b)
    (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (hG : ∀ i, dgr G i ≤ 7) (hH : ∀ i, dgr (flpT G c e a b) i ≤ 7) :
    T24.flpA (word G) c.val e.val a.val b.val = word (flpT G c e a b) ∧ T24.flpD (dw G) c.val e.val (wd {a, b}) = dw (flpT G c e a b) ∧
    T24.updF (nb G) (word G) (dw G) a.val b.val c.val e.val (word (flpT G c e a b)) (dw (flpT G c e a b)) = nb (flpT G c e a b) := by
  refine ⟨flpA_word sym loop ce ab ne, flpD_word sym loop ce ab ne ac ae bc be, ?_⟩
  have ne' : c ≠ e := fun k => by rw [k, loop] at ce; exact Bool.false_ne_true ce
  set H := flpT G c e a b with hH'
  change (nb G + T24.tm4 (word H) (dw H) _ _ _ _) - T24.tm4 (word G) (dw G) _ _ _ _ = _
  rw [tm4_word hH, tm4_word hG, nb_update G H {a, b, c, e}, sum4 _ ne ac ae bc be ne', sum4 _ ne ac ae bc be ne']
  intro v hv
  simp only [mem_insert, mem_singleton, not_or] at hv
  rw [hH', flpT_hood sym ce ab]
  simp [hv]
end
end P24.Walk
