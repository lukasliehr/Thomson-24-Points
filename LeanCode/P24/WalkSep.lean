import P24.WalkTheta
/-! # A flip keeps the property that induced cycles separate: the cases -/
namespace P24.Walk
open Finset Hull24
section
variable {T : AdjTable} {y z p q : Vertex} (F : FlipAt T y z p q)
include F
theorem FlipAt.swap : FlipAt T y z q p :=
  ⟨F.m, F.full, F.conn, F.sep, F.yz, by rw [F.com, pair_comm], F.ne.symm, (F.m.sym _ _).trans F.pq, by rw [inter_comm]; exact F.opp⟩
theorem FlipAt.iff_swap (a b : Vertex) : flpT T y z q p a b = flpT T y z p q a b := by
  rw [Bool.eq_iff_iff, F.iff, F.swap.iff]; unfold Two; tauto
theorem FlipAt.cut {C : Finset Vertex} (r : RingSet T C) : ∃ P, ClosedOn T (univ \ C) P ∧ (∃ i, i ∉ C ∧ P i) ∧ ∃ j, j ∉ C ∧ ¬P j := by
  have := F.sep C r
  rw [F.full] at this
  unfold Linked at this
  push Not at this
  obtain ⟨P, cl, i, hi, pi, j, hj, pj⟩ := this
  exact ⟨P, cl, ⟨i, by simpa using hi, pi⟩, j, by simpa using hj, pj⟩
omit F in
theorem closed_not {T : AdjTable} (m : Mesh T) {K : Finset Vertex} {P : Vertex → Prop} (h : ClosedOn T K P) : ClosedOn T K fun v => ¬P v :=
  fun a b ha hb e n k => n (h b a hb ha (m.rev e) k)
/-- the two opposite vertices of an edge of an induced cycle lie on different sides -/
theorem FlipAt.same {C : Finset Vertex} (r : RingSet T C) (lk : Linked T C) (hy : y ∈ C) (hz : z ∈ C) {P : Vertex → Prop} (cl : ClosedOn T (univ \ C) P)
    (pp : P p) (pq : P q) : ∀ x, x ∉ C → P x := by
  intro x hx
  have cl' : ClosedOn T (support T \ C) P := by rw [F.full]; exact cl
  refine F.m.reach_out r lk (by rw [F.full]; exact F.conn) hy cl' ?_ x (by rw [F.full]; simpa using hx)
  intro x yx hx
  by_contra n
  have zy : z ∈ hood T y ∩ C := by simp [F.yz, hz]
  obtain ⟨y1, z1, e⟩ := other_of_pair (r.2.1 y hy) zy
  have hy1 : y1 ∈ hood T y ∧ y1 ∈ C := by rw [← mem_inter, e]; simp
  have key := F.m.erase_linked (F.m.link y) (fun _ h => F.m.link_reg h) hy1.1 (fun v => v ∉ C ∧ ¬P v) (by
    intro a b ha hb ab ⟨a1, a2⟩
    have bC : b ∉ C := fun k => by
      have : b ∈ hood T y ∩ C := mem_inter.mpr ⟨(mem_erase.mp hb).2, k⟩
      rw [e, mem_insert, mem_singleton] at this
      rcases this with rfl | h
      · rcases F.third (hood_mem.mp (mem_erase.mp ha).2) (F.m.rev ab) with rfl | rfl
        · exact a2 pp
        · exact a2 pq
      · exact (mem_erase.mp hb).1 h
    exact ⟨bC, fun k => a2 (cl b a (by simpa using bC) (by simpa using a1) (F.m.rev ab) k)⟩) x
    (mem_erase.mpr ⟨fun e => hx (e ▸ hy1.2), hood_mem.mpr yx⟩) ⟨hx, n⟩ z (mem_erase.mpr ⟨z1, hood_mem.mpr F.yz⟩)
  exact key.1 hz
/-- closed sets of the new graph -/
theorem FlipAt.lift {s : Finset Vertex} {P : Vertex → Prop} (cl : ClosedOn T (univ \ s) P) (h : p ∉ s → q ∉ s → (P p ↔ P q)) :
    ClosedOn (flpT T y z p q) (univ \ s) P := by
  intro a b ha hb e pa
  rcases F.iff.mp e with ⟨h1, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cl a b ha hb h1 pa
  · exact (h (by simpa using ha) (by simpa using hb)).mp pa
  · exact (h (by simpa using hb) (by simpa using ha)).mpr pa
theorem FlipAt.hood_ne {v : Vertex} (h1 : v ≠ y) (h2 : v ≠ z) (h3 : v ≠ p) (h4 : v ≠ q) : hood (flpT T y z p q) v = hood T v := by
  ext w; rw [hood_mem, hood_mem, F.iff]; unfold Two; tauto

/-- neither pair lies in the cycle -/
theorem FlipAt.easy {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (h1 : ¬(y ∈ s ∧ z ∈ s)) (h2 : ¬(p ∈ s ∧ q ∈ s)) :
    ¬Linked (flpT T y z p q) (univ \ s) := by
  intro lk
  have eq {a b : Vertex} (ha : a ∈ s) (hb : b ∈ s) : flpT T y z p q a b = T a b := by
    rw [Bool.eq_iff_iff, F.iff]
    constructor
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h.1, absurd ⟨ha, hb⟩ h2, absurd ⟨hb, ha⟩ h2]
    · intro h; refine .inl ⟨h, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h1 ⟨ha, hb⟩, h1 ⟨hb, ha⟩]
  have r' : RingSet T s := by
    refine ⟨r.1, fun i hi => ?_, fun i hi j hj k hk a b => ?_⟩
    · rw [← r.2.1 i hi]; congr 1; ext w
      simp only [mem_inter, hood_mem]
      exact and_congr_left fun hw => by rw [eq hi hw]
    · rw [← eq hk hi]; exact r.2.2 i hi j hj k hk (by rw [eq hi hj]; exact a) (by rw [eq hj hk]; exact b)
  obtain ⟨P, cl, ⟨i, hi, pi⟩, j, hj, pj⟩ := F.cut r'
  refine pj (lk P (F.lift cl fun hp hq => ?_) i (by simpa using hi) pi j (by simpa using hj))
  have via (w : Vertex) (hw : w ∉ s) (h1 : T w p = true) (h2 : T w q = true) : P p ↔ P q := by
    have mw : w ∈ univ \ s := by simpa using hw
    have mp : p ∈ univ \ s := by simpa using hp
    have mq : q ∈ univ \ s := by simpa using hq
    exact ⟨fun k => cl w q mw mq h2 (cl p w mp mw (F.m.rev h1) k), fun k => cl w p mw mp h1 (cl q w mq mw (F.m.rev h2) k)⟩
  by_cases hy : y ∈ s
  · exact via z (fun k => h1 ⟨hy, k⟩) F.nb.1.2 F.nb.2.2
  · exact via y hy F.nb.1.1 F.nb.2.1
/-- the cycle passes `y p z` -/
theorem FlipAt.corner {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (hy : y ∈ s) (hz : z ∈ s) (hp : p ∈ s) :
    ¬Linked (flpT T y z p q) (univ \ s) := by
  intro lk
  have m := F.m
  obtain ⟨⟨yp, zp⟩, yq, zq⟩ := F.nb
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  have R1 {a b : Vertex} (h : T a b = true) (h' : ¬Two y z a b) : flpT T y z p q a b = true := F.iff.mpr (.inl ⟨h, h'⟩)
  have ryp : flpT T y z p q y p = true := R1 yp (by unfold Two; rintro (h | h); exacts [n3 h.2.symm, n5 h.1])
  have rzp : flpT T y z p q z p = true := R1 zp (by unfold Two; rintro (h | h); exacts [n5 h.1.symm, n1 h.2.symm])
  have rpy : flpT T y z p q p y = true := R1 (m.rev yp) (by unfold Two; rintro (h | h); exacts [n1 h.1.symm, n3 h.1.symm])
  have rpz : flpT T y z p q p z = true := R1 (m.rev zp) (by unfold Two; rintro (h | h); exacts [n1 h.1.symm, n3 h.1.symm])
  have rpq : flpT T y z p q p q = true := F.iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have ryq : flpT T y z p q y q = true := R1 yq (by unfold Two; rintro (h | h); exacts [n4 h.2.symm, n5 h.1])
  have rqy : flpT T y z p q q y = true := R1 (m.rev yq) (by unfold Two; rintro (h | h); exacts [n2 h.1.symm, n4 h.1.symm])
  have hq : q ∉ s := fun k => by
    have := r.2.2 y hy p hp q k ryp rpq; rw [rqy] at this; exact absurd this (by simp)
  have pn : hood (flpT T y z p q) p ∩ s = {y, z} := by
    refine (eq_of_subset_of_card_le ?_ (by rw [r.2.1 p hp, card_pair n5])).symm
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hood_mem.mpr rpy, hy⟩
    · exact mem_inter.mpr ⟨hood_mem.mpr rpz, hz⟩
  have eq {a b : Vertex} (ha : a ∈ s) (hb : b ∈ s) (h : ¬Two y z a b) : flpT T y z p q a b = T a b := by
    rw [Bool.eq_iff_iff, F.iff]
    constructor
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h.1, absurd hb hq, absurd ha hq]
    · intro k; exact .inl ⟨k, h⟩
  -- the end of the shortcut
  have ends (a b : Vertex) (ab : Two y z a b) : (hood T a ∩ s.erase p).card = 2 := by
    have ha : a ∈ s := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hb : b ∈ s := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have e : T a b = true := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.yz, m.rev F.yz]
    have nab : flpT T y z p q a b = false := by
      rw [Bool.eq_false_iff]; intro k
      rcases F.iff.mp k with h | h
      · exact h.2 ab
      · unfold Two at h ab; rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> first | exact n1 h | exact n2 h | exact n3 h | exact n4 h
    have ap : p ∈ hood (flpT T y z p q) a ∩ s := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hp, ryp, rzp]
    have bp : b ≠ p := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have : hood T a ∩ s.erase p = insert b ((hood (flpT T y z p q) a ∩ s).erase p) := by
      ext w
      simp only [mem_inter, mem_erase, mem_insert, hood_mem]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases wb : w = b
        · exact .inl wb
        · refine .inr ⟨h2, ?_, h3⟩
          rw [eq ha h3 (fun k => wb (by unfold Two at k ab; rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> first | exact k2 | exact absurd k1 n5 | exact absurd k1.symm n5))]
          exact h1
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨e, bp, hb⟩
        · refine ⟨?_, h1, h3⟩
          rwa [eq ha h3 (fun k => by
            have : w = b := by unfold Two at k ab; rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> first | exact k2 | exact absurd k1 n5 | exact absurd k1.symm n5
            rw [this, nab] at h2; exact absurd h2 (by simp))] at h2
    rw [this, card_insert_of_notMem (by simp [nab]), card_erase_of_mem ap, r.2.1 a ha]
  have r' : RingSet T (s.erase p) := by
    refine ⟨⟨y, mem_erase.mpr ⟨n1, hy⟩⟩, fun i hi0 => ?_, fun i hi j hj k hk a b => ?_⟩
    · obtain ⟨ip, hi⟩ := mem_erase.mp hi0
      by_cases iy : i = y
      · exact ends i z (.inl ⟨iy, rfl⟩)
      by_cases iz : i = z
      · exact ends i y (.inr ⟨iz, rfl⟩)
      rw [← r.2.1 i hi]; congr 1; ext w
      simp only [mem_inter, mem_erase, hood_mem]
      constructor
      · rintro ⟨h1, -, h3⟩; refine ⟨?_, h3⟩; rw [eq hi h3 (by unfold Two; tauto)]; exact h1
      · rintro ⟨h1, h3⟩
        refine ⟨by rwa [eq hi h3 (by unfold Two; tauto)] at h1, ?_, h3⟩
        rintro rfl
        have : i ∈ hood (flpT T y z w q) w ∩ s := by
          refine mem_inter.mpr ⟨hood_mem.mpr ?_, hi⟩
          rw [eq h3 hi (by unfold Two; tauto), m.sym, ← eq hi h3 (by unfold Two; tauto)]; exact h1
        rw [pn] at this; simp only [mem_insert, mem_singleton] at this; tauto
    · obtain ⟨ip, hi⟩ := mem_erase.mp hi; obtain ⟨jp, hj⟩ := mem_erase.mp hj; obtain ⟨kp, hk⟩ := mem_erase.mp hk
      by_contra c
      have c : T k i = true := by simpa using c
      have no (u v w : Vertex) (t : Two y z u v) (hw : w ∈ s) (wp : w ≠ p) (h1 : T u w = true) (h2 : T v w = true) : False := by
        have : w = p ∨ w = q := by
          rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [F.third h1 h2, F.third h2 h1]
        rcases this with rfl | rfl; exacts [wp rfl, hq hw]
      by_cases t1 : Two y z i j
      · exact no i j k t1 hk kp (m.rev c) b
      by_cases t2 : Two y z j k
      · exact no j k i t2 hi ip (m.rev a) c
      by_cases t3 : Two y z k i
      · exact no k i j t3 hj jp (m.rev b) a
      have := r.2.2 i hi j hj k hk (by rw [eq hi hj t1]; exact a) (by rw [eq hj hk t2]; exact b)
      rw [eq hk hi t3, c] at this; exact absurd this (by simp)
  obtain ⟨P, cl, ⟨i, hi, pi⟩, j, hj, pj⟩ := F.cut r'
  -- a neighbour of `p` outside the cycle
  obtain ⟨w, hw, wn⟩ : ∃ w ∈ hood T p, w ∉ ({y, z} : Finset Vertex) := exists_mem_notMem_of_card_lt_card (by
    rw [card_pair n5]; have := m.min p (by rw [F.full]; simp); omega)
  have ws : w ∉ s := fun k => wn (by
    rw [← pn]; refine mem_inter.mpr ⟨hood_mem.mpr ?_, k⟩
    rw [eq hp k (by unfold Two; rintro (h | h); exacts [n1 h.1.symm, n3 h.1.symm])]; exact hood_mem.mp hw)
  have wpn : w ≠ p := fun e => ws (e ▸ hp)
  have Pw : P p ↔ P w := by
    have h1 : p ∈ univ \ s.erase p := by simp
    have h2 : w ∈ univ \ s.erase p := by simp [ws]
    exact ⟨cl _ _ h1 h2 (hood_mem.mp hw), cl _ _ h2 h1 (m.rev (hood_mem.mp hw))⟩
  have move (i : Vertex) (hi : i ∉ s.erase p) : ∃ i', i' ∉ s ∧ (P i ↔ P i') := by
    by_cases e : i = p
    · exact ⟨w, ws, e ▸ Pw⟩
    · exact ⟨i, fun k => hi (mem_erase.mpr ⟨e, k⟩), Iff.rfl⟩
  obtain ⟨i', hi', ei⟩ := move i hi
  obtain ⟨j', hj', ej⟩ := move j hj
  have cl' : ClosedOn T (univ \ s) P := fun a b ha hb => cl a b (by simp at ha ⊢; exact fun _ => ha) (by simp at hb ⊢; exact fun _ => hb)
  exact pj (ej.mpr (lk P (F.lift cl' fun h => absurd hp h) i' (by simpa using hi') (ei.mp pi) j' (by simpa using hj')))
end
end P24.Walk
